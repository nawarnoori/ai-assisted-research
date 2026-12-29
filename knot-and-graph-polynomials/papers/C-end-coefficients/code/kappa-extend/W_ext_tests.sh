#!/usr/bin/env bash
# Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
# Build and run: see README.md of the folder code.
# Tests of both extension programs against complete lists. For every pair of class sizes a <= b at rank R the graphs with |f| >= t, a pair of adjacent
# vertices of degree 2 and classes a, b must be found. usage: W_ext_tests.sh WORK R EXTRA SECONDS LIST_OF_RANK_R MINF LISTS_OF_SMALLER_RANK...
#   t = max(F1 + EXTRA, MINF); F1, F2 from the table of complete lists. A run that needs more than SECONDS is reported as stopped.
cd "$(dirname "$0")"; W=$1 R=$2 X=$3 T=$4 ALL=$5 MINF=$6; shift 6; export OMP_NUM_THREADS=1; mkdir -p $W || exit 1
for a in $(seq $R $((2*R-1))); do for b in $(seq $a $((2*R-1))); do read F1 F2 <<< $(python3 W_bounds.py $R $a $b); t=$((F1+X)); [ $t -lt $MINF ] && t=$MINF
 for prog in Q2 W; do o=$W/$prog-$R-$a-$b
  if [ $prog = W ]; then nice -n 19 timeout $T ./W_bin/W_extend g2 $R $a $b $t $F1 $F2 "$@" > $o.txt 2> $o.log; else nice -n 19 timeout $T ./Q2_bin/Q2_extend $R $a $b $t Q2_largest_by_sizes_to9.txt "$@" > $o.txt 2> $o.log; fi
  code=$?; if [ $code = 0 ]; then echo "$prog rank $R $(./W_bin/W_extend cmp $a $b $t $o.txt $ALL)"; elif [ $code = 124 ]; then echo "$prog rank $R classes $a,$b |f|>=$t: stopped after $T s"; else echo "$prog rank $R classes $a,$b |f|>=$t: FAILED with code $code: $(tail -n 1 $o.txt)"; fi; done; done; done; echo "finished rank $R"
