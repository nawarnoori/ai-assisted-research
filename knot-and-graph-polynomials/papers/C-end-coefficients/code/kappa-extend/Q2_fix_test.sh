#!/usr/bin/env bash
# Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
# Build and run: see README.md of the folder code.
# Test of the correction in Q2_extend.cpp. Every graph of rank 6 or 7 that is stored with classes p,p+2 but can also have classes p+1,p+1
# is given to the program as its only starting graph, for classes p+3,p+3 in rank one higher. The program must use it: "1 graphs in the lists, 1 cores".
# The graphs found are compared with those of W_extend, which has its own code. usage: Q2_fix_test.sh PROGRAM     (Q2_bin/Q2_extend_before_fix must fail)
export OMP_NUM_THREADS=2; cd "$(dirname "$0")"; P=$1; w=$(mktemp -d); [ -f Q2_fixed/L7all.txt ] || zcat Q2_out/lists/L7all.txt.gz > Q2_fixed/L7all.txt; bad=0; n=0
while read -r r p q f rest; do [ "$q" = $((p+2)) ] && [ "$f" -ge 4 ] || continue; n=$((n+1)); echo "$r $p $q $f $rest" > $w/g; c=$((p+3)); [ $r = 6 ] && { F1=6; F2=13; } || { F1=10; F2=21; }; t=$((f+F1-2))
  a=$(timeout 100 $P $((r+1)) $c $c $t Q2_largest_by_sizes_to9.txt $w/g 2>&1 > $w/new); b=$(timeout 100 ./W_bin/W_extend g2 $((r+1)) $c $c $t $F1 $F2 $w/g 2>&1 > $w/other)
  k=$(grep -o '[0-9]* cores' <<< "$a"); x=$(grep -vc end $w/new); y=$(grep -vc end $w/other); tail -n1 $w/new | grep -q ^end && tail -n1 $w/other | grep -q ^end || y="$y (not finished)"
  [ "$k" = "0 cores" ] || [ "$x" != "$y" ] && { bad=$((bad+1)); s=FAIL; } || s=ok
  echo "$s: rank $r, stored as $p,$q, |f| = $f, used for classes $c,$c, |f| >= $t: $k with classes; graphs found $x, by W_extend $y"
done < <(python3 W_disconnected.py Q2_out/lists/M6.txt Q2_fixed/L7all.txt | grep '^ ')
echo "$n starting graphs, $bad failures"; rm -r $w; [ $bad = 0 ]
