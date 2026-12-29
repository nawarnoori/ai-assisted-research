#!/bin/bash
# Usage: distinct.sh DIR. Counts knots and different Jones polynomials with d >= 3 in the files written by census.
# Column 1 is d, column 5 the polynomial, column 6 the smaller of the polynomial and its mirror image.
cd "$1"; export LC_ALL=C
T="dart_small.tsv own_18a.tsv own_19a.tsv dart_18n.tsv dart_19n.tsv"
for d in 3 4 5 6; do
  echo "d=$d knots $(cat $T | awk -F'\t' -v d=$d '$1==d' | wc -l) different $(cat $T | awk -F'\t' -v d=$d '$1==d{print $5}' | sort -u | wc -l) different up to mirror image $(cat $T | awk -F'\t' -v d=$d '$1==d{print $6}' | sort -u | wc -l)"
done
echo "d>=3 up to 17 crossings: polynomials (up to mirror image, with multiplicity) in our own tables and in the Dartmouth table:"
cmp <(cat own_upto16.tsv own_17.tsv own_17a.tsv | cut -f1-4,6 | sort) <(cut -f1-4,6 dart_small.tsv | sort) && echo identical
