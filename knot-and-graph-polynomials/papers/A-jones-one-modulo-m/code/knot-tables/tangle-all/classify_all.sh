#!/bin/bash
# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Collects the hit lines of all tangle-all runs (check-outputs/all_tangles_raw_*_part*.csv),
# finds the diagrams of the knots they name, writes one line per tangle with describe.py
# (which also recomputes each Jones polynomial with the Python bracket of tangles.py), and
# sorts the tangles into knots by HOMFLY-PT polynomial with regina_classify.py in the
# SageMath container (one core).
# Usage (from knot-tables): bash tangle-all/classify_all.sh NAME
# Output: ../check-outputs/all_tangles_described_NAME.csv and all_tangles_classified_NAME.txt
cd "$(dirname "$0")/.."
NAME=$1
RAW=tangle-all/raw_current.csv
# EXCLUDE (optional, from the environment) names runs to leave out, for example a run that
# is still writing its files: EXCLUDE=knots19 bash tangle-all/classify_all.sh NAME
cat $(ls ../check-outputs/all_tangles_raw_*_part*.csv | grep -v "${EXCLUDE:-no run is left out}") | grep -v ',exact$' | sort -u > $RAW
cut -d, -f1 $RAW | sort -u > tangle-all/names_current.txt
cut -d, -f1 tangle-all/seeds_for_hits.csv | sort -u > tangle-all/names_known.txt
comm -23 tangle-all/names_current.txt tangle-all/names_known.txt > tangle-all/names_missing.txt
if [ -s tangle-all/names_missing.txt ]; then
    (cat twist/anchored/seeds_all_upto16.csv census/seeds_17a.csv census/seeds_17n.csv; zcat ../deploy-lengths/parts18/*.gz ../deploy-lengths/parts19/*.gz) \
        | grep -F -w -f tangle-all/names_missing.txt | cut -d, -f1,2 >> tangle-all/seeds_for_hits.csv
    sort -u -o tangle-all/seeds_for_hits.csv tangle-all/seeds_for_hits.csv
fi
timeout 3600 python3 tangle-all/describe.py tangle-all/families_4.txt tangle-all/seeds_for_hits.csv $RAW --jones > ../check-outputs/all_tangles_described_$NAME.csv
cp ../check-outputs/all_tangles_described_$NAME.csv tangle-all/described_current.csv
timeout 3600 docker run --rm --cpus=1 -v "$PWD":/work sagemath/sagemath:latest sage -python /work/tangle-all/regina_classify.py \
    /work/tangle-all/described_current.csv /work/tangle-all/seeds_for_hits.csv > ../check-outputs/all_tangles_classified_$NAME.txt 2>&1
head -n 1 ../check-outputs/all_tangles_classified_$NAME.txt
grep "^p = " ../check-outputs/all_tangles_classified_$NAME.txt
