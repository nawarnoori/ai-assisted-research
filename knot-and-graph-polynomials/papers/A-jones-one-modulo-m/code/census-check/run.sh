#!/bin/bash
# Repeats the whole census check of Paper A (Theorems 1.2 and 1.3, Table 2) with a second program.
# Usage: code/census-check/run.sh CENSUS_FOLDER WORK_FOLDER [THREADS]
#   CENSUS_FOLDER  holds the eleven files of B. Burton's census that are listed in census.sha256
#                  (https://people.smp.uq.edu.au/BenjaminBurton/knots/)
#   WORK_FOLDER    receives the compiled program and the results; it needs about 50 MB
# It checks the checksums, computes the Jones polynomial of every knot in the files, and compares the counts with
# Table 2 and Table 1 of paper.tex. It needs Rust, Python 3, bzip2 and tar.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
census=$(cd "$1" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
threads=${3:-$(nproc)}
(cd "$census" && sha256sum -c "$here/census.sha256")
CARGO_TARGET_DIR="$work/target" cargo build --release --offline --manifest-path "$here/Cargo.toml"
program="$work/target/release/census-check"
echo "start $(date +%T)"
for part in 3-12 13-16; do
  tar -xOjf "$census/all_$part.tar.bz2" --wildcards '*.csv' | "$program" "$threads" > "$work/$part.txt"
  echo "$part $(tail -1 "$work/$part.txt") $(date +%T)"
done
for part in 17n-satellite 18n-satellite 19n-satellite 17n-hyp 17a-hyp 18n-hyp 18a-hyp 19a-hyp 19n-hyp; do
  bzcat "$census/$part.csv.bz2" | "$program" "$threads" > "$work/$part.txt"
  echo "$part $(tail -1 "$work/$part.txt") $(date +%T)"
done
python3 -I "$here/compare.py" "$work" "$here/../../paper.tex"
