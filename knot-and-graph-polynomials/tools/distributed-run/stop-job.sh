#!/usr/bin/env bash
# Used for: general version of the scripts that ran the searches of Paper C (end coefficients) on shared machines.
# Stops the job of this folder at once. It is safe to run when nothing is running.
# It ends only this user's processes that are named run-job.sh or like the program in job.conf and that work in this very folder, so
# every other program is left alone, also the same job in another folder. usage: stop-job.sh
set -u
cd "$(dirname "$0")" || exit 1
. ./job.conf
here=$(pwd -P)
program=$(basename "$PROGRAM"); program=${program:0:15}      # the kernel keeps 15 letters of a name
own() {   # the process ids of this folder's processes with the exact name $1
    local pid
    for pid in $(pgrep -u "$(id -u)" -x "$1"); do
        [ "$(readlink "/proc/$pid/cwd")" = "$here" ] && echo "$pid"
    done
}
# The watchdog ends its workers itself when it is asked to stop.
for pid in $(own run-job.sh); do kill -TERM "$pid" 2>/dev/null; done
sleep 2
# Whatever is left, including paused processes.
for pid in $(own run-job.sh) $(own "$program"); do kill -KILL "$pid" 2>/dev/null; done
rm -f pids/*.pid
sleep 1      # a killed process stays in the process list for a moment
if [ -n "$(own "$program")$(own run-job.sh)" ]; then echo "processes of this job are STILL RUNNING in $here"; exit 1; fi
echo "no process of this job is running in $here"
