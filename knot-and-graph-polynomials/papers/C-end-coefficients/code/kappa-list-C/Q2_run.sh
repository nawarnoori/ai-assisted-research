#!/usr/bin/env bash
# Used for: program C: Proposition prop:values, Theorem thm:twelve, Theorem thm:betti.
# Build and run: see README.md of the folder code.
# Run Q2_list in parts that can be resumed. A part counts as finished when its output file ends with the line "end ...".
# usage: Q2_run.sh PROGRAM FOLDER PROCESSES MINF RANK CAP PARTS Y...     (Y: sizes of the smaller class, in this order)
prog=$1 out=$2 n=$3 minf=$4 r=$5 cap=$6 parts=$7; shift 7; mkdir -p "$out"; export prog out minf r cap parts
for y in "$@"; do for p in $(seq 0 $((parts - 1))); do echo "$y $p"; done; done | nice -n 19 xargs -P "$n" -L1 bash -c '
  f=$out/r$r-y$0-p$1; [ "$(tail -n 1 "$f.txt" 2>/dev/null | cut -c1-3)" = end ] && exit 0
  Q_MINF=$minf "$prog" $r $cap $1 $parts $0 $0 > "$f.tmp" 2> "$f.log" && mv "$f.tmp" "$f.txt"'
