#!/usr/bin/env bash
# Used for: Remark rem:golden.
# Build and run: see README.md of the folder code.
# All reduced bipartite circle graphs of rank R (sizes R..2R-1 of the smaller class) from program E of paper 4, tested with D19_check.
# usage: D19_rank8.sh FOLDER_WITH_S_gen_AND_D19_check RANK PROCESSES PARTS       (the lists themselves stay in FOLDER/rRANK)
B=$1 R=$2 n=$3 parts=$4; export B R parts; mkdir -p "$B/r$R"; ulimit -v 3000000
for N in $(seq $((2*R-1)) -1 "$R"); do for p in $(seq 0 $((parts-1))); do echo "$N $p"; done; done | xargs -P "$n" -L1 bash -c '
 f=$B/r$R/n$0-p$1; timeout 1800 nice -n 19 $B/S_gen fast $R $0 0 $1 $parts > $f.txt 2> $f.log && timeout 900 nice -n 19 $B/D19_check graphs $f.txt > $f.out; tail -n 1 $f.log'
