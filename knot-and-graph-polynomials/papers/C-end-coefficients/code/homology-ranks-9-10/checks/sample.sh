#!/usr/bin/env bash
# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
# Time a sample of the parts of a rank. usage: sample.sh RANK SIZES STEP FOLDER    (runs the parts 0, STEP, 2 STEP, ... in one process, at most 30 minutes)
# Every size has 256 parts, so with an odd STEP all sizes are sampled evenly.
set -eu; here=$(cd "$(dirname "$0")/.." && pwd); mkdir -p "$4"
/usr/bin/time -f "%M KB at most" timeout 1800 nice -n 19 "$here/betti9" run "$1" "$2" 0 "$3" "$4/sample-r$1-$2-step$3.txt"
