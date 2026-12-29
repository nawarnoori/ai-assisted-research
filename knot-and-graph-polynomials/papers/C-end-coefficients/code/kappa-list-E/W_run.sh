#!/usr/bin/env bash
# Used for: program E: Proposition prop:values, Theorem thm:twelve.
# Build and run: see README.md of the folder code.
# Rank 10 with W_gen (chord model), graphs with |f| >= 50. usage: W_run.sh PROCESSES PARTS N...   A part is finished when its log has the line "done".
cd "$(dirname "$0")"; n=$1; export parts=$2; shift 2
for N in "$@"; do for p in $(seq 0 $((parts-1))); do echo "$N $p"; done; done | nice -n 19 xargs -P "$n" -L1 bash -c 'f=W_out/r10-n$0-p$1of$parts; grep -q "^done" $f.log 2>/dev/null && exit 0; ./W_bin/W_gen fast 10 $0 50 $1 $parts > $f.txt 2> $f.log'
