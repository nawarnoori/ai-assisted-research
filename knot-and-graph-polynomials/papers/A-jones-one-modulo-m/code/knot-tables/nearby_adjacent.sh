#!/bin/bash
# twist/all-lengths/watch_new_knots.sh calls this. It needs diagrams_nearby.py in the same folder and the program adjacent-scan of jones-scan. How to run the programs: see README.md of the paper folder.
# Look for a small knot with three crossings such that changing any non-empty set of them
# gives the unknot, among other drawings of the candidate knots.
#
# usage (from knot-tables): bash nearby_adjacent.sh CANDIDATES HEIGHT LIMIT WORKERS OUTPUT_NAME
#   CANDIDATES is a file of "name,knot signature" lines, for example a part of
#   twist/alexander_one_upto16.csv (the knots with Alexander polynomial 1, which is a
#   necessary condition). For each knot, Regina (diagrams_nearby.py) writes up to LIMIT
#   other drawings that use at most HEIGHT extra crossings, four knots at a time. The Rust
#   program adjacent-scan then tests every drawing with WORKERS threads.
# Output: twist/OUTPUT_NAME.csv (one line per triple of crossings found), the drawings in
# twist/OUTPUT_NAME/, and the counts printed by adjacent-scan in twist/OUTPUT_NAME.log.
cd "$(dirname "$0")"
CANDIDATES=$1; HEIGHT=$2; LIMIT=$3; WORKERS=$4; OUT=$5
mkdir -p "twist/$OUT"
tr ',' ' ' < "$CANDIDATES" | xargs -P 4 -L 1 bash -c 'timeout 600 docker run --rm -v "$PWD":/work sagemath/sagemath:latest sage -python /work/diagrams_nearby.py "$0" "$1" '"$HEIGHT $LIMIT"' > "twist/'"$OUT"'/$0.csv" 2>> "twist/'"$OUT"'/log.txt"'
cat "twist/$OUT"/1*.csv | nice -n 10 ./jones-scan/target/release/adjacent-scan "$WORKERS" > "twist/$OUT.csv" 2> "twist/$OUT.log"
echo "drawings: $(cat "twist/$OUT"/1*.csv | wc -l); triples found: $(wc -l < "twist/$OUT.csv")"
tail -2 "twist/$OUT.log"
