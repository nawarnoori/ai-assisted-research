#!/bin/bash
# Paper A uses this for test (d), Montesinos knots. How to run it: see README.md of the paper folder.
# Runs the Montesinos search for the primes 5 and 7 over a list of sizes, one after the
# other, each with a time limit of three hours. Each line of the list is
# "TANGLES MAX_CROSSINGS": the number of rational tangles in the ring and the largest
# total number of crossings. Extra single crossings between the ends: up to 3 of either kind.
# Hits go to montesinos/out/tT_nN_s3_5_7.csv, the summary line of each run to
# montesinos/run.log. Usage (from knot-tables): nohup bash montesinos/run_queue.sh WORKERS &
cd "$(dirname "$0")/.."
WORKERS=${1:-8}
while read -r tangles crossings; do
    name=t${tangles}_n${crossings}_s3_5_7
    start=$(date +%s)
    timeout 10800 nice -n 10 ./jones-scan/target/release/montesinos-scan $WORKERS $tangles $crossings 3 5 7 > montesinos/out/$name.csv 2> montesinos/out/$name.log
    status=$?
    echo "$(date +%H:%M:%S) $name ended with status $status after $(( $(date +%s) - start )) seconds: $(wc -l < montesinos/out/$name.csv) hit lines; $(tail -n 1 montesinos/out/$name.log)" >> montesinos/run.log
done <<LIST
4 24
5 24
6 24
3 26
4 26
5 26
6 26
7 26
3 28
4 28
5 28
6 28
LIST
echo "$(date +%H:%M:%S) queue done" >> montesinos/run.log
