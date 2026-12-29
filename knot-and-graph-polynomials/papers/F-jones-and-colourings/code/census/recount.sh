#!/bin/bash
# Runs recount.cpp on the five tables of Remark 5.8. The tables are public but not part of this folder.
# Run: bash recount.sh PROGRAM FOLDER > recount.txt     FOLDER holds the tables of the Dartmouth archive (*.tar.xz)
# and our own tables of alternating knots, jones_18a.csv and jones_19a.csv.
P=$1; A=$2
for f in "$A"/*.xz; do case $f in *18n_hyp*|*19n_hyp*) ;; *) tar -xOf "$f";; esac; done | "$P" small_tables
"$P" alternating_18 < "$A/jones_18a.csv"
"$P" alternating_19 < "$A/jones_19a.csv"
tar -xOf "$A/18n_hyp_jones.tar.xz" | "$P" nonalternating_18
tar -xOf "$A/19n_hyp_jones.tar.xz" | "$P" nonalternating_19
