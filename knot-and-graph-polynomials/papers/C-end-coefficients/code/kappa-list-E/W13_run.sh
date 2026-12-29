#!/usr/bin/env bash
# Used for: program E: Proposition prop:values, Theorem thm:twelve.
# Build and run: see README.md of the folder code.
# Rank 10, smaller class 19 (so both classes have 19 vertices), |f| >= 50, with W_gen (chord model): the second method for the list
# that Q2_list_filter made. usage: W13_run.sh PROCESSES PARTS     A part is finished when its log has a line that begins with "done".
# Every part may take at most 45 minutes, so 80 parts can use at most 60 core-hours.
cd "$(dirname "$0")"; export parts=$2
seq 0 $((parts-1)) | nice -n 19 xargs -P "$1" -I{} bash -c 'f=W13_out/r10-n19-p{}of$parts; grep -q "^done" $f.log 2>/dev/null && exit 0; s=$(date +%s); timeout 45m ./W_bin/W_gen fast 10 19 50 {} $parts > $f.txt 2> $f.log; echo "exit $? seconds $(( $(date +%s) - s ))" >> $f.log'
echo "$(date): $(grep -l "^done" W13_out/r10-n19-p*of$parts.log | wc -l) of $parts parts finished" >> W13_out/finished.txt
