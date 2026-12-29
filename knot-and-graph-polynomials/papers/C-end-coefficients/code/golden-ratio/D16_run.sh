#!/bin/bash
# Used for: Remark rem:golden.
# Build and run: see README.md of the folder code.
# D16_run.sh: all runs of D16_mc for the D16 report. At most eight run at a time, each with a time limit and at the
# lowest priority. Run it in this folder after  g++ -O2 -std=c++17 -o D16_mc D16_mc.cpp .
# The outputs go to D16_out/. Afterwards run D16_opt_run.sh (optimisers) and D16_sum.py (sums of the counts).
O=D16_out
mkdir -p $O
PHI=1.6180339887498949
J="timeout 5400 nice -n 19 ./D16_mc"
{
# 1. Walks at the bound phi^rank. "first": places of the first picture only. "both": places of both pictures.
#    "pair": first picture, and a pair of adjacent vertices with two neighbours each counts as a place (D16_PAIR=1).
#    "nopair": first picture, the walk looks for pictures of value above 1 without such a pair (D16_PAIR=2).
echo "$J walk 12 1500000 22 $PHI 1 1 $O/walk_first_seed12.txt D16_hard_pictures.txt > $O/walk_first_seed12.out 2>&1"
echo "$J walk 11 1500000 20 $PHI 1 1 $O/walk_first_seed11.txt D16_hard_pictures.txt > $O/walk_first_seed11.out 2>&1"
for sd in 11 12 13 14 15; do echo "D16_DUAL=1 $J walk $sd 3000000 $((-4+2*sd)) $PHI 1 1 $O/walk_both_seed$sd.txt D16_hard_pictures.txt > $O/walk_both_seed$sd.out 2>&1"; done
for sd in 21 22 23; do echo "D16_DUAL=1 $J walk $sd 4000000 $((22+2*(sd-21))) $PHI 1 1 $O/walk_both_seed$sd.txt D16_primal_tight_pictures.txt > $O/walk_both_seed$sd.out 2>&1"; done
for sd in 31 32 33; do echo "D16_PAIR=1 $J walk $sd 1500000 $((18+2*(sd-31))) $PHI 1 1 $O/walk_pair_seed$sd.txt D16_hard_pictures.txt > $O/walk_pair_seed$sd.out 2>&1"; done
for sd in 41 42 43 44; do echo "D16_PAIR=1 $J walk $sd 1500000 $((18+2*(sd-41))) $PHI 1 1 $O/walk_pair_seed$sd.txt D16_primal_tight_pictures.txt > $O/walk_pair_seed$sd.out 2>&1"; done
for sd in 51 52 53 54; do echo "D16_PAIR=2 $J walk $sd 1500000 $((18+2*(sd-51))) $PHI 1 1 $O/walk_nopair_seed$sd.txt D16_primal_tight_pictures.txt > $O/walk_nopair_seed$sd.out 2>&1"; done
for sd in 55 56 57; do echo "D16_PAIR=2 $J walk $sd 1500000 $((16+2*(sd-55))) $PHI 1 1 $O/walk_nopair_seed$sd.txt D16_hard_pictures.txt > $O/walk_nopair_seed$sd.out 2>&1"; done
# 2. Counts at the bound phi^rank with both pictures: R = terms fully reduced, U = terms as the proof names them.
for M in R U; do
  if [ $M = R ]; then C="D16_W=$PHI,1,1 D16_COUNT=1 D16_DUAL=1 D16_RED=1"; else C="D16_W=$PHI,1,1 D16_COUNT=1 D16_DUAL=1"; fi
  for N in 4 5 6 7 8; do echo "$C $J exh $N 0 1 > $O/count_${M}_exh$N.out 2>&1"; done
  for K in $(seq 1 46); do echo "$C $J exh 9 $K 47 > $O/count_${M}_exh9_part$K.out 2>&1"; done
  for sd in 2 3; do
    echo "$C $J random $sd 3000000 5 18 > $O/count_${M}_random$sd.out 2>&1"
    echo "$C $J planted $sd 1500000 5 16 > $O/count_${M}_planted$sd.out 2>&1"
    echo "$C $J rich $sd 2000000 4 8 > $O/count_${M}_rich$sd.out 2>&1"
  done
  for f in hard primal_tight named stored broken_pair; do echo "$C $J file D16_${f}_pictures.txt > $O/count_${M}_file_$f.out 2>&1"; done
done
# 3. Records for the optimisers: U = terms as named, numbers of neighbours capped at 7; R = terms reduced, the same classes;
#    S = terms reduced, the 14 finer classes; DR = as R, with the places of both pictures.
for M in U R S DR; do
  case $M in U) E="";; R) E="D16_RED=1";; S) E="D16_RED=1 D16_STAT=1";; DR) E="D16_RED=1 D16_DUAL=1";; esac
  for N in 4 5 6 7; do echo "$E D16_OUT=$O/rec_${M}_exh$N.rec $J exh $N 0 1 > $O/rec_${M}_exh$N.out 2>&1"; done
  for K in 0 2 4 5; do echo "$E D16_OUT=$O/rec_${M}_exh8_$K.rec $J exh 8 $K 6 > $O/rec_${M}_exh8_$K.out 2>&1"; done
  echo "$E D16_OUT=$O/rec_${M}_random1.rec $J random 1 300000 5 16 > $O/rec_${M}_random1.out 2>&1"
  echo "$E D16_OUT=$O/rec_${M}_planted1.rec $J planted 1 300000 6 14 > $O/rec_${M}_planted1.out 2>&1"
  echo "$E D16_OUT=$O/rec_${M}_rich1.rec $J rich 1 300000 4 8 > $O/rec_${M}_rich1.out 2>&1"
  echo "$E D16_OUT=$O/rec_${M}_named.rec $J file D16_named_pictures.txt > $O/rec_${M}_named.out 2>&1"
done
# 4. The picture with 17 points of D12 section 19.2 and one of the pictures of D16_primal_tight_pictures.txt, every place printed.
echo "D16_W=$PHI,1,1 D16_SHOW=1 D16_DUAL=1 D16_RED=1 $J file D16_show_pictures.txt > $O/show_two_pictures.out 2>&1"
} > $O/jobs.txt
xargs -P 8 -d '\n' -I{} sh -c '{}' < $O/jobs.txt
echo "all jobs finished"
