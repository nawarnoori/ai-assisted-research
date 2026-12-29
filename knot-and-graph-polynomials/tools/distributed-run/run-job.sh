#!/bin/bash
# The first line names bash directly on purpose, so that the process is listed under the name "run-job.sh", which is how stop-job.sh
# recognises the watchdog.
#
# Runs one machine's share of a long job at the lowest priority and keeps it out of the way of everything else on that machine.
# Used for: general version of the scripts that ran the searches of Paper C (end coefficients) on shared machines.
#
# usage: run-job.sh DEADLINE_EPOCH RESERVE_CORES WORKERS FIRST_PROCESS PROCESSES
#        run-job.sh DEADLINE_EPOCH resume
#   The job is shared by PROCESSES processes on all machines, with the numbers 0, 1, 2, ... This machine runs WORKERS of them, starting
#   with the number FIRST_PROCESS (see assignment.txt). Process p does every part whose number leaves the remainder p when divided by
#   PROCESSES, and writes to out/NAME-pP.txt. What is computed is stated in the file job.conf in this folder.
#   "resume" repeats the last call in this folder, whose arguments are in the file last-run. The program leaves out the parts that are
#   already in its output file.
#   The script never runs longer than MAX_DAYS days, also when DEADLINE_EPOCH is later.
#
# This script changes nothing outside its own folder and needs no special rights. It stays running as a watchdog: once a second it
# measures how many cores the rest of the machine is using, lets a worker run only while RESERVE_CORES cores would still be free, and
# pauses the others. It stops everything and leaves a file called `gave-up` if one of the limits below is passed. When this script
# ends, for any reason, it stops every worker. If it is killed without warning, the workers end by themselves after their current part.
#
# Limits, which job.conf or the environment can change (README.md explains the values):
#   MIN_AVAILABLE_GB  (6)    stop if less memory than this is available on the machine
#   LOAD_PERCENT      (120)  stop if the 5-minute load average is above this percentage of the number of cores
#   FAR_OVER_PERCENT  (200)  stop if the 1-minute load average stays above this percentage for FAR_OVER_SECONDS (60)
#   QUIET_SECONDS     (5)    a paused worker is let go again only after so many quiet seconds in a row, one worker at a time
#   MEMORY_MB         (1024) largest address space of one worker
#   MAX_DAYS          (4)    longest time that the script runs

set -u
cd "$(dirname "$0")" || exit 1
[ -s job.conf ] || { echo "no file job.conf in this folder"; exit 2; }
# Values from the environment win over those of job.conf, which must use the form VARIABLE=${VARIABLE:-value} for limits.
. ./job.conf
DEADLINE=${1:-}
if [ "${2:-}" = resume ]; then
    [ -s last-run ] || { echo "no file last-run: nothing to carry on"; exit 1; }
    set -- "$DEADLINE" $(cat last-run)
fi
[ $# -eq 5 ] || { echo "five arguments are needed, or DEADLINE and the word resume; see the top of this script"; exit 2; }
for x in "$@"; do case $x in *[!0-9]*|'') echo "not a number: $x"; exit 2;; esac; done
RESERVE=$2
WORKERS=$3
FIRST=$4
PROCESSES=$5
[ "$WORKERS" -ge 1 ] && [ $(( FIRST + WORKERS )) -le "$PROCESSES" ] || { echo "WORKERS must be positive and FIRST_PROCESS + WORKERS at most PROCESSES"; exit 2; }
LOAD_PERCENT=${LOAD_PERCENT:-120}
FAR_OVER_PERCENT=${FAR_OVER_PERCENT:-200}
FAR_OVER_SECONDS=${FAR_OVER_SECONDS:-60}
MIN_AVAILABLE_GB=${MIN_AVAILABLE_GB:-6}
QUIET_SECONDS=${QUIET_SECONDS:-5}
MEMORY_MB=${MEMORY_MB:-1024}
MAX_DAYS=${MAX_DAYS:-4}
LATEST=$(( $(date +%s) + MAX_DAYS * 24 * 3600 ))
[ "$DEADLINE" -le "$LATEST" ] || DEADLINE=$LATEST
# Two watchdogs in one folder would start the same parts twice.
if [ -e pids/watchdog.pid ] && [ "$(cat "/proc/$(cat pids/watchdog.pid)/comm" 2>/dev/null)" = run-job.sh ]; then
    echo "a watchdog is already running in this folder"; exit 1
fi
# The watchdogs of two jobs on one machine pause each other's workers. So this one does not start while another one of the same user
# exists. ALLOW_OTHERS=1 is only for the rehearsal, where two folders on one machine stand for two machines.
if [ -z "${ALLOW_OTHERS:-}" ]; then
    for pid in $(pgrep -u "$(id -u)" -x run-job.sh); do
        [ "$pid" = $$ ] || { echo "another run-job.sh (process $pid) is running on this machine, not started"; exit 1; }
    done
fi
# Wrong arguments should stop here with a message, not in every worker.
"$PROGRAM" "${ARGS[@]}" --count-parts > /dev/null || { echo "$PROGRAM does not accept the arguments in job.conf"; exit 2; }
JOBS=($(seq 0 $(( WORKERS - 1 ))))

CORES=$(nproc)
TICKS=$(getconf CLK_TCK)
mkdir -p out logs pids
rm -f gave-up
echo $$ > pids/watchdog.pid
echo "$RESERVE $WORKERS $FIRST $PROCESSES" > last-run
# The program ends after its current part when this process no longer exists, so no worker is left without a watchdog.
export CG_WATCHDOG=$$

log() { echo "$(date -u +%H:%M:%S) $*" >> logs/watchdog.log; }

# One worker runs the program once, on one thread, on the parts of one process number.
worker() {
    local index=$1 pid status number=$(( FIRST + $1 ))
    # A worker that asks for more memory than this is refused by the kernel and exits.
    ulimit -v $(( MEMORY_MB * 1024 ))
    log "worker $index: starting process $number of $PROCESSES"
    # chrt -i 0 asks for the "idle" scheduling class and nice 19 is the lowest priority. nice and chrt replace themselves with the
    # program, so the process id recorded below is that of the program itself, which the watchdog measures, pauses and lets go.
    nice -n 19 chrt -i 0 "$PROGRAM" "${ARGS[@]}" --first "$number" --step "$PROCESSES" --out "out/$NAME-p$number.txt" \
        2>> "logs/$NAME-p$number.log" &
    pid=$!
    echo "$pid" > "pids/search-$index.pid"
    wait "$pid"
    status=$?
    rm -f "pids/search-$index.pid"
    log "worker $index: ended with status $status (0 = finished all its parts)"
}

stop_everything() {
    trap - EXIT INT TERM HUP
    log "stopping every worker"
    # SIGKILL also ends a paused process at once. The programs hold no state worth saving:
    # every finished part is written to the output file the moment it is finished.
    pkill -KILL -P $$ 2>/dev/null
    for file in pids/search-*.pid; do
        [ -e "$file" ] && kill -KILL "$(cat "$file")" 2>/dev/null
    done
    rm -f pids/*.pid
    exit 0
}
trap stop_everything EXIT INT TERM HUP

for index in "${JOBS[@]}"; do
    worker "$index" &
done
log "started ${#JOBS[@]} workers on $CORES cores, reserve $RESERVE cores, until $(date -u -d @$DEADLINE +%Y-%m-%dT%H:%MZ)"

# Total busy time of the whole machine, in clock ticks, from the first line of /proc/stat.
host_busy_ticks() {
    local label user nice system idle iowait irq softirq steal rest
    read -r label user nice system idle iowait irq softirq steal rest < /proc/stat
    echo $(( user + nice + system + irq + softirq + steal ))
}

# Processor time used so far by our own workers, in clock ticks.
our_ticks() {
    local total=0 file pid fields
    for file in pids/search-*.pid; do
        [ -e "$file" ] || continue
        pid=$(cat "$file" 2>/dev/null) || continue
        # Fields 14 and 15 of /proc/PID/stat are the time spent in user and system mode.
        fields=$(cut -d' ' -f14,15 "/proc/$pid/stat" 2>/dev/null) || continue
        set -- $fields
        total=$(( total + $1 + $2 ))
    done
    echo "$total"
}

# A load average such as "2.93" as a whole number of hundredths, here 293.
hundredths() {
    local whole=${1%.*} fraction=${1#*.}
    echo $(( 10#$whole * 100 + 10#${fraction:0:2} ))
}

give_up() {
    log "GIVING UP on this machine: $1"
    echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) $1" > gave-up
    stop_everything
}

seconds_far_over=0
previous_host=$(host_busy_ticks)
previous_ours=$(our_ticks)
previous_time=$(date +%s%N)
quiet_seconds=0
allowed=0

while [ "$(date +%s)" -lt $(( DEADLINE + 20 )) ]; do
    sleep 1

    available_kb=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
    if [ "$available_kb" -lt $(( MIN_AVAILABLE_GB * 1024 * 1024 )) ]; then
        give_up "only $(( available_kb / 1024 )) MB of memory is still available on the machine"
    fi

    read -r load1 load5 rest < /proc/loadavg
    load1=$(hundredths "$load1")
    load5=$(hundredths "$load5")
    if [ "$load5" -gt $(( CORES * LOAD_PERCENT )) ]; then
        give_up "5-minute load average $load5/100 is above $LOAD_PERCENT percent of $CORES cores"
    fi
    if [ "$load1" -gt $(( CORES * FAR_OVER_PERCENT )) ]; then
        seconds_far_over=$(( seconds_far_over + 1 ))
        if [ "$seconds_far_over" -ge "$FAR_OVER_SECONDS" ]; then
            give_up "1-minute load average stayed above $FAR_OVER_PERCENT percent of $CORES cores for $FAR_OVER_SECONDS seconds"
        fi
    else
        seconds_far_over=0
    fi

    now_host=$(host_busy_ticks)
    now_ours=$(our_ticks)
    now_time=$(date +%s%N)
    elapsed_ticks=$(( (now_time - previous_time) * TICKS / 1000000000 ))
    [ "$elapsed_ticks" -le 0 ] && continue
    delta_ours=$(( now_ours - previous_ours ))
    [ "$delta_ours" -lt 0 ] && delta_ours=0      # A worker ended and a new one began.
    # Cores in use by everything except our workers, in hundredths of a core.
    others=$(( ( (now_host - previous_host) - delta_ours ) * 100 / elapsed_ticks ))
    [ "$others" -lt 0 ] && others=0
    previous_host=$now_host; previous_ours=$now_ours; previous_time=$now_time

    # How many workers may run so that RESERVE cores stay free.
    room=$(( (CORES * 100 - others - RESERVE * 100) / 100 ))
    [ "$room" -lt 0 ] && room=0
    if [ "$room" -lt "$allowed" ]; then
        allowed=$room            # Give way at once.
        quiet_seconds=0
    elif [ "$room" -gt "$allowed" ]; then
        quiet_seconds=$(( quiet_seconds + 1 ))
        # Take a core back only after QUIET_SECONDS quiet seconds in a row, one core at a time.
        if [ "$quiet_seconds" -ge "$QUIET_SECONDS" ]; then
            allowed=$(( allowed + 1 ))
            quiet_seconds=0
        fi
    else
        quiet_seconds=0
    fi

    running=0
    for file in pids/search-*.pid; do
        [ -e "$file" ] || continue
        pid=$(cat "$file" 2>/dev/null) || continue
        if [ "$running" -lt "$allowed" ]; then
            kill -CONT "$pid" 2>/dev/null && running=$(( running + 1 ))
        else
            kill -STOP "$pid" 2>/dev/null
        fi
    done
    log "load $load1/100 $load5/100, others use $others/100 cores, allowed $allowed, running $running"

    # Stop early once every worker has finished.
    if ! pgrep -P $$ > /dev/null; then
        log "all workers finished"
        break
    fi
done
stop_everything
