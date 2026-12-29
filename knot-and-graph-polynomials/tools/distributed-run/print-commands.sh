#!/usr/bin/env bash
# Used for: general version of the scripts that ran the searches of Paper C (end coefficients) on shared machines.
# Prints the commands that copy, start, check, stop and collect the job on the machines in assignment.txt. It connects to no machine:
# read the printed lines, and run them yourself. usage: print-commands.sh [FOLDER_ON_THE_MACHINES] [RESERVE_CORES] [DAYS]
set -eu
cd "$(dirname "$0")"
. ./job.conf
folder=${1:-job-$NAME} reserve=${2:-2} days=${3:-4}
list=$(grep -v '^#' assignment.txt | grep .)
next=0
while read -r host workers first; do
    [ "$first" = "$next" ] || { echo "assignment.txt: $host starts at $first, but the next free number is $next" >&2; exit 1; }
    next=$(( next + workers ))
done <<< "$list"
echo "# $next processes in all"
echo "# 1. copy"
while read -r h w f; do echo "ssh $h 'mkdir -p $folder' && scp $PROGRAM job.conf run-job.sh stop-job.sh $h:$folder/"; done <<< "$list"
echo "# 2. start"
while read -r h w f; do echo "ssh $h 'cd $folder || exit; nohup setsid ./run-job.sh \$(date -d \"+$days days\" +%s) $reserve $w $f $next > run.log 2>&1 < /dev/null &'"; done <<< "$list"
echo "# 3. check: a file gave-up says why the script stopped by itself; \"all workers finished\" means that this machine is done"
while read -r h w f; do echo "ssh $h 'cd $folder; cat run.log; cat gave-up 2>/dev/null; grep -c \"^end \" out/*.txt; tail -n 1 logs/watchdog.log'"; done <<< "$list"
echo "# 4. stop, and carry on later"
while read -r h w f; do echo "ssh $h '$folder/stop-job.sh'"; echo "ssh $h 'cd $folder || exit; nohup setsid ./run-job.sh \$(date -d \"+$days days\" +%s) resume > run.log 2>&1 < /dev/null &'"; done <<< "$list"
echo "# 5. collect and merge"
while read -r h w f; do echo "mkdir -p results/$h && scp '$h:$folder/out/*.txt' results/$h/"; done <<< "$list"
echo "./merge results/*/*.txt"
