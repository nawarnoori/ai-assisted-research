#!/bin/sh
# Remark 5.6. Computes the polynomials of the further sample of 13 600 braid words with two separately written programs,
# compares them, and counts the different polynomials, alone and together with the words of Section 7.
# Run ../reproduce_counts.sh first, with the same WORK_FOLDER. The second program needs g++ and about half an hour on one core.
# Run: sh sample.sh WORK_FOLDER THREADS
set -e
cd "$(dirname "$0")"
W=$1; T=${2:-4}
: > "$W/sample.words"
while read n kind seed count; do python3 generate_subgroup_words.py $n $kind $seed $count >> "$W/sample.words"; done <<'LIST'
6 N 1 1500
7 N 2 1500
7 N1 3 2500
6 N1 4 2500
7 N2 5 2500
8 N 6 800
8 N1 7 800
8 N2 8 1500
LIST
"$W/jones_near_minus_one" "$T" < "$W/sample.words" > "$W/sample.out"
{ echo "further sample"; python3 ../count_polynomials.py "$W/sample.out"
  echo "further sample and all words of Section 7"
  python3 ../count_polynomials.py "$W/sample.out" "$W/out_first.txt" "$W"/out_sums1?.txt "$W"/out_cubes2?.txt "$W/out_cables.txt" "$W/out_pretzel.txt" "$W/out_plat.txt" "$W/out_platmix.txt" "$W/out_torus.txt"
} > ../../outputs/further_sample/count_polynomials.txt
g++ -O2 -DMOD -o "$W/second_bracket" second_bracket.cpp
python3 closed_braid_diagrams.py < "$W/sample.words" | "$W/second_bracket" > "$W/sample_second.out"
python3 compare_programs.py "$W/sample.out" "$W/sample_second.out" > ../../outputs/further_sample/two_programs.txt
