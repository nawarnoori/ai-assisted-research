#!/bin/bash
# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Checks that the Rust program tangle-all and the exact Python version reference.py write
# exactly the same lines (all lines, including the exact unknot cases) on:
#   - the first 20 knots of twist/all-lengths/hit_seeds.csv (knots with row hits),
#   - every 40000th knot of twist/anchored/seeds_all_upto16.csv (43 knots of 10 to 16 crossings),
# for the primes 5 and 7 and the families of FAMILIES (default tangle-all/families_4.txt).
# Also checks that every row hit of row-all-lengths whose seed is in hit_seeds.csv is found
# by tangle-all as a row of the same length.
# Usage (from knot-tables): bash tangle-all/check_against_reference.sh [FAMILIES] > ../check-outputs/all_tangles_check_reference.txt
cd "$(dirname "$0")/.."
FAM=${1:-tangle-all/families_4.txt}
TMP=$(mktemp -d)
head -20 twist/all-lengths/hit_seeds.csv > $TMP/in.csv
awk 'NR % 40000 == 1' twist/anchored/seeds_all_upto16.csv >> $TMP/in.csv
echo "input: $(wc -l < $TMP/in.csv) knots; families: $FAM ($(wc -l < $FAM))"
timeout 600 ./tangle-all/target/release/tangle-all $FAM 5,7 --exact < $TMP/in.csv > $TMP/rust.csv 2> $TMP/rust.log
timeout 7200 nice -n 5 python3 tangle-all/reference.py $FAM 5,7 --exact < $TMP/in.csv > $TMP/ref.csv 2> $TMP/ref.log
echo "Rust:   $(cat $TMP/rust.log)"
echo "Python: $(cat $TMP/ref.log)"
if cmp -s $TMP/rust.csv $TMP/ref.csv; then echo "RESULT: the two outputs are identical ($(wc -l < $TMP/rust.csv) lines)"; else echo "RESULT: THE OUTPUTS DIFFER"; diff $TMP/rust.csv $TMP/ref.csv | head -20; fi
echo
echo "Row hits of row-all-lengths against tangle-all (all of hit_seeds.csv, families $FAM):"
timeout 600 ./tangle-all/target/release/tangle-all $FAM 5,7 < twist/all-lengths/hit_seeds.csv > $TMP/seeds.csv 2> /dev/null
cat ../found/lengths-laptop-2026-12-24/*.csv twist/all-lengths/all_hits_current.csv | grep -v ',exact$' > $TMP/rows.csv
python3 - $TMP/seeds.csv $TMP/rows.csv <<'EOF'
import csv, sys
mine = set()
for r in csv.reader(open(sys.argv[1])):
    if r[3] in ("0", "1") and r[4].lstrip("-").isdigit():
        mine.add((r[0], int(r[1]), int(r[2]), int(r[4])))
seeds = {r[0] for r in csv.reader(open("twist/all-lengths/hit_seeds.csv"))}
rows = set()
for r in csv.reader(open(sys.argv[2])):
    if r[4] == "one" and r[3] in ("5", "7") and r[2] != "every" and r[0] in seeds:
        rows.add((r[0], int(r[1]), int(r[3]), 2 * int(r[2]) - 1))
missing = sorted(x for x in rows if x not in mine)
print("row-all-lengths hit lines (moduli 5 and 7, seed known):", len(rows), "; found by tangle-all:", len(rows) - len(missing), "; missing:", missing[:10])
EOF
rm -rf $TMP
