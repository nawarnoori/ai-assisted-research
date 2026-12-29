#!/bin/bash
# The complete run for rank 11 with a smaller class of 20 vertices. It is the script of the recorded run with other paths and with the build commands added.
# Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
# First the faster version of program C (13,580 trees in 1,358 groups), then the search of the package in ../circle-graphs (4,096 parts in
# 128 groups), then the comparison of the two sets. usage: src/D22_run.sh OUT     OUT is a new folder; about 5 GB are written to it.
# It uses eight processes at the lowest priority and 17 hours of processor time. The same command carries on after an interruption.
[ -n "$1" ] || { echo "usage: $0 OUT"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); code=$(cd "$here/../.." && pwd); mkdir -p "$1"; cd "$1" || exit 1
exec 9> lock; flock -n 9 || { echo "already running"; exit 1; }
mkdir -p bin keysC keysE logC logE
flags="-O3 -march=native -std=c++20 -I$code/homology-ranks-9-10/referee -I$code/kappa-list-C -I$here/../circle-graphs/include"
for p in C E merge; do [ -x bin/$p ] || g++ $flags "$here/D22_$p.cpp" -o bin/$p || exit 1; done
cp "$here/../results/trees11-21" .     # made by: D22_trees 21 > T-21; python3 -I D22_prefilter.py 11 T-21 > trees11-21
export Q_TREES=$PWD/trees11
echo "start $(date)" >> run.log
seq 0 1357 | D22_BOUND=1 D22_SHOW=100 nice -n 19 xargs -P 8 -I{} timeout 36000 bin/C 11 20 {} 1358 keysC logC/{} && echo "C finished $(date)" >> run.log
seq 0 127 | nice -n 19 xargs -P 8 -I{} timeout 36000 bin/E 11 20 4096 {} 128 keysE logE/{} && echo "E finished $(date)" >> run.log
for m in 20 21; do nice -n 19 timeout 7200 bin/merge $m keysC keysE; done > compare.txt 2>&1
echo "compared $(date)" >> run.log
