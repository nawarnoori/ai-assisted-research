#!/bin/bash
# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Collects every all-lengths hit that is not an exact unknot polynomial (hosts' copies in
# found/lengths-2026-12-23/ and the laptop's in found/lengths-laptop-2026-12-24/), adds
# the diagrams of seed knots that are still missing to twist/all-lengths/hit_seeds.csv,
# and sorts the hits into knots by HOMFLY-PT polynomial with classify_hits.py (Regina).
# Usage (from knot-tables): bash twist/all-lengths/classify_all.sh OUTPUT_NAME
cd "$(dirname "$0")/../.."
OUT=../check-outputs/$1.txt
cat ../found/lengths-2026-12-23/*/*.csv ../found/lengths-laptop-2026-12-24/*.csv | grep -v ',exact$' | sort -u > twist/all-lengths/all_hits_current.csv
cut -d, -f1 twist/all-lengths/all_hits_current.csv | sort -u | grep -vxF -f <(cut -d, -f1 twist/all-lengths/hit_seeds.csv) > twist/all-lengths/missing_names.txt
if [ -s twist/all-lengths/missing_names.txt ]; then
    (cat census/seeds_17n.csv; zcat ../deploy-lengths/parts18/*.gz ../deploy-lengths/parts19/*.gz) | grep -F -w -f twist/all-lengths/missing_names.txt | cut -d, -f1,2 >> twist/all-lengths/hit_seeds.csv
    sort -u -o twist/all-lengths/hit_seeds.csv twist/all-lengths/hit_seeds.csv
fi
docker run --rm --cpus=3 -v "$PWD":/work sagemath/sagemath:latest sage -python /work/twist/all-lengths/classify_hits.py /work/twist/all-lengths/all_hits_current.csv > "$OUT" 2>&1
head -n 1 "$OUT"; grep -A3 "NOT A TABLE" "$OUT" | cut -c1-200
