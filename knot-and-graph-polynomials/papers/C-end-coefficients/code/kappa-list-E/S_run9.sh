#!/bin/bash
# Used for: program E: Proposition prop:values, Theorem thm:twelve.
# Build and run: see README.md of the folder code.
# Rank 9 with S_gen, all sizes of the smaller class, graphs with |f| >= 35. Four processes at nice 19.
cd "$(dirname "$0")"; mkdir -p r9
for n in 15 14 13 12 11 10 9 17 16; do for p in $(seq 0 15); do echo $n $p; done; done | xargs -P4 -n2 sh -c 'nice -n19 ./S_gen fast 9 $0 35 $1 16 > r9/$0_$1.txt 2>r9/$0_$1.log'
