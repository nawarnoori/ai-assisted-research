#!/bin/bash
# all families of H2_links; results in H2_links_*.txt.  One at a time.
cd "$(dirname "$0")"; R=../../run-capped.sh
printf '%s\n' "walk 5 11 3000" "walk 7 11 3000" "walk 9 11 1500" "walk 11 11 600" "mixed 5 12 5000" "mixed 7 12 5000" "mixed 9 12 2500" "mixed 11 12 1000" "walkmixed 5 13 3000" "walkmixed 7 13 5000" "walkmixed 9 13 2500" "walkmixed 11 13 1000" "sum 7 14 3000" "sum 9 14 1500" "sum 11 14 600" "split 7 15 2000" "split 9 15 1000" "split 11 15 300" "big 5 17 5000" "big 7 17 5000" "big 9 17 2500" "big 11 17 700" "walk2 5 16 3000" "walk2 7 16 3000" "walk2 9 16 1500" "walk2 11 16 500" |
 xargs -P 1 -I{} bash -c 'set -- {}; bash '$R' 6 3000s ./H2_links $1 $2 $3 $4 > H2_links_$1_$2.txt 2>&1'
