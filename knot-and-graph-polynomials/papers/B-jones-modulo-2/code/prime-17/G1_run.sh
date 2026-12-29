#!/bin/bash
# Runs G1_search for one isotropic vector in 4 parts at once (4 programs, 2 GB each, efficiency cores).
# usage: bash G1_run.sh NAME STORE STREAM V3     (V1 = "0:1", V2 = "0:1,1:1"; see G1-prime-17.md, section 5)
# Output: G1_search_NAME_partK.out for K = 0..3.
cd "$(dirname "$0")"
name="$1"; store="$2"; stream="$3"; v3="$4"
for part in 0 1 2 3; do
  bash ../../run-capped.sh 2 4h ./G1_search 17 "$store" "$stream" "$part" 4 "0:1" "0:1,1:1" "$v3" \
    > "G1_search_${name}_part${part}.out" 2>&1 &
done
wait
