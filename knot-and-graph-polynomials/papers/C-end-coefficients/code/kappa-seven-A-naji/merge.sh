#!/usr/bin/env bash
# Used for: Proposition prop:values, rank 7, program A with Naji's equations.
# Build and run: cargo build --release --offline.
# Put the output files of all processes together, check them and print the result.
#
# usage: merge.sh RANK FILE [FILE ...]      for example: ./merge.sh 8 results/*/kappa-rank8-p*.txt
#
# The script reports every part that is missing and every part that appears more than once.
# It ends with status 0 only if each part appears exactly once and every printed graph
# passes the checks in merge.py; only then is the largest |f| the result of the full search.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
rank=$1; shift
exec python3 -I "$here/merge.py" "$rank" "$("$here/kappa8" count "$rank")" "$@"
