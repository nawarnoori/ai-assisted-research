#!/usr/bin/env bash
# Used for: program D: Proposition prop:values.
# Build and run: see README.md of the folder code.
# Collect the output of R_polygon and compare it with the stored lists of Q_list.
# usage: R_collect.sh WORKFOLDER    (needs R_convert there; p8/, p9/, p9_16/ and p9_17/ hold the output of R_polygon)
here="$(cd "$(dirname "$0")" && pwd)"; cd "$1" || exit 1; export LC_ALL=C
key() { awk '{print $1, $4, $5}' "$@" | sort -u; }      # rank, |f|, canonical form
sizes() { awk '/^sizes/{k=$2" "$3" "$4; n[k]+=$6; if(!(k in b)||$8>b[k])b[k]=$8} END{for(k in b)print k, b[k], n[k]}' "$@" | sort -n -k2 -k3; }
key p8/*.txt > new8; ./R_convert q "$here/Q_list_rank8_from22.txt" 2>/dev/null | key > old8
echo "rank 8, |f| >= 22: R_polygon $(wc -l < new8) graphs, Q_list $(wc -l < old8) graphs, equal: $(cmp -s new8 old8 && echo yes || echo NO)"
key p9_16/*.txt > new9; ./R_convert q "$here/Q_list_rank9_smaller16_from35.txt" 2>/dev/null | key > old9
echo "rank 9, smaller class 16, |f| >= 35: R_polygon $(wc -l < new9) graphs, Q_list $(wc -l < old9) graphs, equal: $(cmp -s new9 old9 && echo yes || echo NO)"
echo "finished parts with M = 16: $(cat p9_16/*.log | grep -c '^rank') of 24; with M = 17: $(cat p9_17/*.log | grep -c '^rank') of 24; finished values of M at rank 9 below 16:" $(cat p9/*.log | awk '/^rank/{print $3}' | sort -n)
key p9/*.txt p9_16/*.txt p9_17/*.txt > all9; echo "rank 9, |f| >= 35, all sizes: $(wc -l < all9) graphs up to isomorphism; |f|:number" $(awk '{n[$2]++} END{for(f in n)print f":"n[f]}' all9 | sort -n)
echo "rank, smaller class, larger class, largest |f|, number of sets found"; sizes p8/*.log; sizes p9/*.log p9_16/*.log p9_17/*.log
