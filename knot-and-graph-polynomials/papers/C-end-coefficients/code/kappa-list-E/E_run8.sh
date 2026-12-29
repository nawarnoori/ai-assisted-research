#!/bin/bash
# Used for: program E: Proposition prop:values, Theorem thm:twelve.
# Build and run: see README.md of the folder code.
# Rank 8 with S_gen, all sizes of the smaller class, graphs with |f| >= 22. Four processes at nice 19, under a minute.
cd "$(dirname "$0")"; mkdir -p r8
for n in 15 14 13 12 11 10 9 8; do for p in $(seq 0 7); do echo $n $p; done; done | xargs -P4 -n2 sh -c 'nice -n19 ./S_gen fast 8 $0 22 $1 8 > r8/$0_$1.txt 2>r8/$0_$1.log'
cat r8/*.log > E_rank8.log; cat r8/*.txt > E_rank8_from22.txt
