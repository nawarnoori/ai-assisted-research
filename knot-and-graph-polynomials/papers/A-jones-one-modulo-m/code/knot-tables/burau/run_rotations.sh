#!/bin/bash
# Paper A uses this for test (e), the search through the Burau representation. How to run it: see README.md of the paper folder.
# Runs burau-order in its mode "one word per rotation class" for each "P LENGTH" pair
# given, one after the other, with a time limit of 8 hours each. The program prints the
# 4-strand braid words of exactly LENGTH letters whose Burau matrix modulo P has finite
# order up to a power of t although the braid is not a root of a power of the full twist.
# Printed words go to burau/out/rotations_pP_lenLENGTH.csv, the counts to burau/run.log.
# Usage (from knot-tables): bash burau/run_rotations.sh WORKERS "5 16" "7 16" ...
cd "$(dirname "$0")/.."
mkdir -p burau/out
W=$1; shift
for job in "$@"; do
    read -r p length <<< "$job"
    out=burau/out/rotations_p${p}_len${length}.csv
    timeout 28800 nice -n 10 ./jones-scan/target/release/burau-order $W $p $length rotations > $out 2> burau/out/last_error_rotations.txt
    echo "$(date '+%m-%d %H:%M:%S') exit $? : $(cat burau/out/last_error_rotations.txt) ; $(wc -l < $out) words printed" >> burau/run.log
done
