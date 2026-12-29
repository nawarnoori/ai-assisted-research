#!/bin/sh
# Repeats the large tests of Section 7: the counts of links and of different polynomials, and the 3-move pairs.
# Run: sh reproduce_counts.sh WORK_FOLDER THREADS     (needs rustc and python3; 14 minutes or less on four slow cores)
# The summaries are written to ../outputs. The pairs were chosen with generate_pairs.py (seed 77, 30 per group). The large intermediate files stay in WORK_FOLDER.
set -e
cd "$(dirname "$0")"
W=$1; T=${2:-4}
mkdir -p "$W"
BIN="$W/jones_near_minus_one"
rustc -O -o "$BIN" jones_near_minus_one.rs
for seed in 11 12 13; do python3 generate_links.py sums $seed 12000 > "$W/words_sums$seed.txt"; done
for seed in 21 22; do python3 generate_links.py cubes $seed 6000 > "$W/words_cubes$seed.txt"; done
python3 generate_links.py cables 4 12000 > "$W/words_cables.txt"
python3 generate_links.py pretzel 5 8000 > "$W/words_pretzel.txt"
python3 generate_links.py plat 6 5000 > "$W/words_plat.txt"
python3 generate_links.py platmix 7 3000 > "$W/words_platmix.txt"
python3 generate_links.py torus 3 0 > "$W/words_torus.txt"
gzip -dc ../data/words_first_family.txt.gz > "$W/words_first.txt"
for f in sums11 sums12 sums13 cubes21 cubes22 cables pretzel plat platmix torus first; do
  "$BIN" "$T" < "$W/words_$f.txt" > "$W/out_$f.txt"
done
SECOND="$W/out_sums11.txt $W/out_sums12.txt $W/out_sums13.txt $W/out_cubes21.txt $W/out_cubes22.txt $W/out_cables.txt $W/out_pretzel.txt $W/out_plat.txt $W/out_platmix.txt $W/out_torus.txt"
python3 analyse_links.py "$W/out_first.txt" > ../outputs/tests_first_family.txt
python3 analyse_links.py $SECOND > ../outputs/tests_second_family.txt
{ echo "first family"; python3 count_polynomials.py "$W/out_first.txt"
  echo "second family"; python3 count_polynomials.py $SECOND
  echo "both families"; python3 count_polynomials.py "$W/out_first.txt" $SECOND; } > ../outputs/count_polynomials.txt
gzip -dc ../data/words_pairs.txt.gz > "$W/words_pairs.txt"
"$BIN" "$T" < "$W/words_pairs.txt" > "$W/out_pairs.txt"
python3 check_pairs.py "$W/out_pairs.txt" > ../outputs/three_move_pairs.txt
"$BIN" "$T" < ../data/words_large_torus_links.txt > ../outputs/large_torus_links.txt
