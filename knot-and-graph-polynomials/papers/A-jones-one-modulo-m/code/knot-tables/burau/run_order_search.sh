#!/bin/bash
# Paper A uses this for test (e), the search through the Burau representation. How to run it: see README.md of the paper folder.
# Runs burau-order (4-strand braids whose Burau matrix modulo P has finite order up to a
# power of t, and that are not roots of a power of the full twist) for each "P LENGTH"
# pair given, one after the other, with a time limit of 4 hours each.
# Printed words go to burau/out/order_pP_lenLENGTH.csv, the counts to burau/run.log.
# Usage (from knot-tables): bash burau/run_order_search.sh WORKERS "7 16" "5 16" ...
cd "$(dirname "$0")/.."
mkdir -p burau/out
W=$1; shift
for job in "$@"; do
    set -- $job
    out=burau/out/order_p$1_len$2.csv
    timeout 14400 nice -n 10 ./jones-scan/target/release/burau-order $W $1 $2 > $out 2> burau/out/last_error.txt
    echo "$(date '+%m-%d %H:%M:%S') exit $? : $(cat burau/out/last_error.txt) ; $(wc -l < $out) words printed" >> burau/run.log
done
