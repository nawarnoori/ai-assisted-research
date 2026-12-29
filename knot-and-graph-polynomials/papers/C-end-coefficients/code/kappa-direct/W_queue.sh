#!/usr/bin/env bash
# Used for: Theorem thm:twelve and Remark rem:thirteen (kappa(13) = 377), and the last row of Table tab:refined.
# Build and run: see README.md of the folder code. The method is explained in METHOD.md.
# All runs of W_direct that the check of kappa(13) uses at ranks 10 to 12, at most six at once, each at most 5 hours. Each needs less than 10 MB of memory.
# usage: W_queue.sh      Can be started again: a part whose output has a line "done" is left out.
cd "$(dirname "$0")"; mkdir -p W_out/parts
job() { for p in $(seq 0 $(($4-1))); do echo "$1 $2 $3 $p $4"; done; }   # rank, smaller class, smallest |f| to print, parts
{ job 10 19 45 1; job 10 18 45 6; job 10 17 45 60; job 10 16 40 60; job 11 21 120 1; job 11 20 95 60; job 12 22 160 240; job 12 23 200 6
  job 11 19 80 240; job 10 15 30 40; job 10 14 25 40; job 10 13 21 20; job 10 12 99 4; job 10 11 99 1; job 10 10 99 1; } |
xargs -P 6 -L1 bash -c 'f=W_out/parts/r$0-n$1-p$3of$4; grep -q "^done" $f.txt 2>/dev/null && exit 0
  /usr/bin/time -f "seconds %U clock %e kB %M" nice -n 19 timeout 5h ./W_direct $0 $1 $2 $3 $4 > $f.txt 2> $f.time'
echo "queue finished $(date)" >> W_out/queue.log
