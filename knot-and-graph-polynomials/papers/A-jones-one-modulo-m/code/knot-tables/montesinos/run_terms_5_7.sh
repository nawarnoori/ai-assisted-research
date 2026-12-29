#!/bin/bash
# Paper A uses this for test (d), Montesinos knots. How to run it: see README.md of the paper folder.
# Single powers of t modulo 5 and 7 among Montesinos knots up to 26 crossings. The first
# runs of these sizes used a program that looked only for V = 1 modulo 5 or 7; this one
# repeats them with the program that also prints `term` lines (V = t^k, k not 0).
# It waits until the main queue (run_queue.sh) has written "queue done", so that the two
# do not compete for memory. Output: montesinos/out/terms_5_7_tT_n26.csv (all lines the
# program prints), summaries in montesinos/run_terms_5_7.log.
# Usage (from knot-tables): nohup bash montesinos/run_terms_5_7.sh WORKERS &
cd "$(dirname "$0")/.."
W=${1:-8}
until grep -q "queue done" montesinos/run.log; do sleep 60; done
for t in 3 4 5 6 7; do
    out=montesinos/out/terms_5_7_t${t}_n26.csv
    timeout 10800 nice -n 10 ./jones-scan/target/release/montesinos-scan $W $t 26 3 5 7 > $out 2> montesinos/out/terms_5_7_last.log
    echo "$(date '+%m-%d %H:%M:%S') $t tangles up to 26, status $?: $(grep -c '^term' $out) term lines, $(grep -vc '^term' $out) other lines; $(tail -n 1 montesinos/out/terms_5_7_last.log)" >> montesinos/run_terms_5_7.log
done
