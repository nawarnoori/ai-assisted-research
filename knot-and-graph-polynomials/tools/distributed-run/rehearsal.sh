#!/usr/bin/env bash
# Used for: general version of the scripts that ran the searches of Paper C (end coefficients) on shared machines.
# Rehearsal on one machine: two folders stand for two machines with two processes each. A small job is started, stopped, killed, cut
# and carried on, and the result is compared with a run without interruptions. It uses at most four cores for about two minutes.
# usage: rehearsal.sh [FOLDER_OF_THE_PROGRAMS]      (default ../circle-graphs/bin). It connects to no other machine.
set -u
here=$(cd "$(dirname "$0")" && pwd); bin=$(cd "${1:-$here/../circle-graphs/bin}" && pwd) || exit 1
S=$(mktemp -d); bad=0
cleanup() { "$S/A/stop-job.sh" > /dev/null 2>&1; "$S/B/stop-job.sh" > /dev/null 2>&1; rm -rf "$S"; }
trap cleanup EXIT
# This machine may do other work, so the limits of the watchdog are raised for the rehearsal only.
export ALLOW_OTHERS=1 LOAD_PERCENT=1000 FAR_OVER_PERCENT=2000 MIN_AVAILABLE_GB=1 QUIET_SECONDS=1
for h in A B; do
    mkdir -p "$S/$h"; cp "$here"/{run-job.sh,stop-job.sh} "$bin/homology" "$S/$h/"
    printf 'NAME=rehearsal\nPROGRAM=./homology\nARGS=(--rank 9 --sizes 13,14 --parts 200)\n' > "$S/$h/job.conf"
done
later() { date -d "+$1" +%s; }
start() { (cd "$S/$1" && shift && nohup setsid ./run-job.sh "$@" >> run.log 2>&1 < /dev/null &); }
finished() { cat "$S"/[AB]/out/*.txt 2>/dev/null | grep -c '^end '; }
running() { local n=0 p; for p in $(pgrep -x homology); do case "$(readlink "/proc/$p/cwd")" in "$S/$1") n=$((n + 1));; esac; done; echo $n; }
wait_for_parts() { local i; for i in $(seq 120); do [ "$(finished)" -ge "$1" ] && return; sleep 0.5; done; }
say() { if [ "$2" = 0 ]; then echo "ok      $1"; else echo "FAILED  $1"; bad=1; fi; }

start A "$(later 1hour)" 1 2 0 4; start B "$(later 1hour)" 1 2 2 4
wait_for_parts 40
n=$(finished); [ "$n" -ge 40 ] && [ "$n" -lt 400 ]; say "both folders are working: $n of 400 parts are finished" $?
(cd "$S/A" && ./run-job.sh "$(later 1hour)" resume) > /dev/null; [ $? = 1 ]; say "a second start in the same folder is refused" $?
"$S/A/stop-job.sh" > /dev/null; [ "$(running A)" = 0 ] && [ "$(running B)" = 2 ]; say "stop-job.sh ends the workers of folder A and leaves those of folder B alone" $?
kill -KILL "$(cat "$S/B/pids/watchdog.pid")"
# A worker that is paused at that moment cannot see that its watchdog is gone until it is let go, or until stop-job.sh is called.
for p in $(cat "$S"/B/pids/search-*.pid); do kill -CONT "$p" 2>/dev/null; done
for i in $(seq 20); do [ "$(running B)" = 0 ] && break; sleep 0.5; done
[ "$(running B)" = 0 ]; say "the watchdog of folder B is killed without warning: its workers end by themselves" $?
f=$S/A/out/rehearsal-p0.txt; truncate -s -25 "$f"; before=$(finished)
"$bin/merge" "$S"/[AB]/out/*.txt > "$S/m"; [ $? = 1 ] && tail -n 1 "$S/m" | grep -q '^NOT COMPLETE'; say "a last line was cut in the middle: merge says NOT COMPLETE" $?
start B "$(date -d '-17 sec' +%s)" resume; sleep 6; [ ! -e "$S/B/pids/watchdog.pid" ] && [ "$(running B)" = 0 ]; say "a run whose time limit passes ends by itself (the watchdog adds 20 seconds to the limit)" $?
start A "$(later 1hour)" resume; start B "$(later 1hour)" resume; sleep 3
for i in $(seq 600); do [ -e "$S/A/pids/watchdog.pid" ] || [ -e "$S/B/pids/watchdog.pid" ] || break; sleep 1; done
"$bin/merge" "$S"/[AB]/out/*.txt > "$S/m"; s=$?; say "after carrying on ($before parts were there before) merge says: $(tail -n 1 "$S/m")" $s
nice -n 19 "$bin/homology" --rank 9 --sizes 13,14 --parts 200 --threads 4 --out "$S/whole" 2> /dev/null
cmp -s <(sed 's/seconds=.*//' "$S/whole" | sort) <(cat "$S"/[AB]/out/*.txt | sed 's/seconds=.*//' | sort); say "the lines are those of a run without interruptions: nothing is lost or repeated" $?
# The limit for the load: with LOAD_PERCENT=0 any load is too much.
rm -r "$S/A/out"; (cd "$S/A" && LOAD_PERCENT=0 ./run-job.sh "$(later 1hour)" 1 1 0 4); [ -s "$S/A/gave-up" ] && [ "$(running A)" = 0 ]; s=$?; say "too much load: the job stops by itself and says: $(cut -d' ' -f2- "$S/A/gave-up" 2>/dev/null)" $s
echo; [ $bad = 0 ] && echo "REHEARSAL PASSED" || echo "REHEARSAL FAILED"
exit $bad
