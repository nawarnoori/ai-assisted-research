#!/bin/bash
# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Runs tangle-all for the primes 5 and 7 on a list of knots, dealt out round-robin to a
# given number of processes, each cut off by a time limit.
#
# Usage (from knot-tables):
#   bash tangle-all/run_census.sh NAME FAMILIES PROCESSES SECONDS INPUT [INPUT ...]
# INPUT files are name,knot_sig lists, plain or .gz. Output for process k:
#   ../check-outputs/all_tangles_raw_NAME_partK.csv  (hit lines, exact unknot cases only counted)
#   ../check-outputs/all_tangles_raw_NAME_partK.log  (the summary line, or nothing if cut off)
# The program binary is tangle-all/target/release/tangle-all, built with
#   cd jones-scan && CARGO_TARGET_DIR=../tangle-all/target cargo build --release --bin tangle-all
# (a separate build folder, so the binaries of running jobs are never replaced).
cd "$(dirname "$0")/.."
NAME=$1; FAMILIES=$2; PROCS=$3; SECONDS_LIMIT=$4; shift 4
OUT=../check-outputs/all_tangles_raw_${NAME}
echo "$(date +%T) starting $NAME: $PROCS processes, limit $SECONDS_LIMIT s, families $FAMILIES, inputs $*"
for f in "$@"; do case "$f" in *.gz) zcat "$f";; *) cat "$f";; esac; done \
  | split -n r/$PROCS -d --filter="timeout $SECONDS_LIMIT nice -n 5 ./tangle-all/target/release/tangle-all $FAMILIES 5,7 > ${OUT}_\$FILE.csv 2> ${OUT}_\$FILE.log" - part
echo "$(date +%T) finished $NAME"
