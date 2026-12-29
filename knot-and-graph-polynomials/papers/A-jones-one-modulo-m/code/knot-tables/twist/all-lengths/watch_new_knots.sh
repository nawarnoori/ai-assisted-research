#!/bin/bash
# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Every 30 minutes: sorts all hits of the all-lengths test into knots
# (classify_all.sh), and for every knot for 5 that is not in the tables and not yet in
# twist/all-lengths/new_knots_registry.csv runs the standard tests and adds one line:
#   time first seen, volume, seed line, signature of the drawing found,
#   result of Regina's exhaustive simplification (crossings and signature; 20 crossings
#   means the crossing number is exactly 20), and the HOMFLY-PT test modulo 5.
# The search for an unknotting crossing (nearby_adjacent.sh) is run for each new knot too,
# with its result in check-outputs/nearby_unknotting_auto_NAME.txt.
# Stops by itself when no row-all-lengths process is left and one more round is done.
# Usage (from knot-tables): nohup bash twist/all-lengths/watch_new_knots.sh &
cd "$(dirname "$0")/../.."
REG=twist/all-lengths/new_knots_registry.csv
touch $REG
last=0
while true; do
    pgrep -f "row-all-lengths 1 5" > /dev/null || last=$((last + 1))
    stamp=$(date +%m%d_%H%M)
    bash twist/all-lengths/classify_all.sh all_lengths_hits_auto > /dev/null 2>&1
    cp ../check-outputs/all_lengths_hits_auto.txt ../check-outputs/all_lengths_hits_classified_latest.txt
    grep -A3 "^NOT A TABLE" ../check-outputs/all_lengths_hits_auto.txt | awk '
        /^NOT A TABLE/ {vol=$0; sub(/.*volume /,"",vol); sub(/ .*/,"",vol)}
        /signature/ {sig=$2}
        /from/ {line=$4; print vol "," line "," sig}' > twist/all-lengths/current_new.csv
    while IFS=, read -r vol line sig; do
        grep -q "^[^,]*,$vol," $REG && continue
        name="1auto_$(echo $vol | tr -d .)"
        reduced=$(timeout 1500 docker run --rm --cpus=2 --memory=12g -v "$PWD":/work sagemath/sagemath:latest sage -python /work/twist/all-lengths/reduce_21.py 2 "k=$sig" 2>&1 | tail -n 1 | sed 's/.*crossings now: //; s/ ; signature /,/')
        [ -z "$reduced" ] && reduced="no answer in 25 minutes,"
        echo "$name,$sig" > twist/all-lengths/one_knot.csv
        homfly=$(docker run --rm --cpus=1 -v "$PWD":/work sagemath/sagemath:latest sage -python /work/twist/all-lengths/homfly_modulo_5_of_new_knots.py /work/twist/all-lengths/one_knot.csv 2>&1 | head -n 1 | sed 's/.*terms of P - 1: //')
        echo "$stamp,$vol,$line,$sig,$reduced,$homfly" >> $REG
        cp twist/all-lengths/one_knot.csv twist/auto_$name.csv
        bash nearby_adjacent.sh twist/auto_$name.csv 2 300000 4 nearby_unknotting_auto_$name > ../check-outputs/nearby_unknotting_auto_$name.txt 2>&1
    done < twist/all-lengths/current_new.csv
    [ $last -ge 2 ] && break
    sleep 1800
done
echo "$(date +%T) watch ended" >> twist/all-lengths/watch.log
