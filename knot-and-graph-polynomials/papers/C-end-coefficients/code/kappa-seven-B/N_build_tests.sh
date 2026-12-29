#!/bin/bash
# Used for: Proposition prop:values, rank 7, program B.
# Build and run: see README.md of the folder code.
# Commands behind the tests in N-referee-kappa-7.md. W is a scratch folder. Every command has a time limit.
# N_kappa7_copy is ../kappa-seven-A/ (with before-fix/search.rs) with three switches read from the environment:
#   N_FIX=1    hand over the chord word of the right cut (see section 3 of the report)
#   N_THR=t    print graphs with |f| >= t instead of |f| > kappa(r-1)
#   N_TABLE=1  (with "plain 3 0") print the table of the 32768 patterns of four cuts
W=${W:?give a scratch folder}; mkdir -p "$W"
CARGO_TARGET_DIR=$W/tgt timeout 300 cargo build --release --offline --manifest-path N_kappa7_copy/Cargo.toml
g++ -O2 -march=native -pthread N_second.cpp -o "$W/second"; g++ -O2 N_compare.cpp -o "$W/compare"; K=$W/tgt/release/kappa7
for r in 4 5 6; do
  timeout 1800 $K plain $r 0 > $W/plain${r}_0.txt                         # no skipping, every reduced graph
  N_FIX=1 N_THR=0 timeout 1800 $K $r 0 end 1 $W/prune${r}_0.txt           # all skipping rules, every value of f
  timeout 1800 $W/second $r 0 3 $W/second${r}_0.txt 1700
  $W/compare $r $W/plain${r}_0.txt $W/prune${r}_0.txt $W/second${r}_0.txt
done
N_TABLE=1 $K plain 3 0 | cmp - <($W/second table) && echo "tables of four cuts are equal"
timeout 1790 $W/second 7 14 4 $W/second7.txt 1650                         # repeat until "0 tasks left"
