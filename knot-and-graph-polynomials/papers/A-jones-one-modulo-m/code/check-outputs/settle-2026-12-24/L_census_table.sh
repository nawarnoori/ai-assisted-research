#!/bin/bash
# Paper A uses this for a referee's recount of the table of counts from the Dartmouth tables. How to run it: see README.md of the paper folder.
# Referee L: bash L_census_table.sh > L_census_table.txt   (two cores)
cd "$(dirname "$0")"; A=../../knot-tables/dartmouth-jones/archives
# The program and its lists of hits go into the folder B, which is a new temporary folder unless B is set.
B=${B:-$(mktemp -d)}; [ -x "$B/ct" ] || g++ -O2 -o "$B/ct" L_census_table.cpp || exit 1
for f in $A/{03,04,05,06,07,08,09,10,11,12,13,14,15,16,17,18,19}[an]_*_jones.tar.xz; do
  [ -e "$f" ] || continue; b=$(basename $f _jones.tar.xz)
  printf '%s: ' $b; xz -T1 -dc $f | tar -xO | taskset -c 0,1 $B/ct $B/hits_$b.csv
done; echo finished
