#!/bin/bash
# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Runs the all-lengths test (row-all-lengths, the same program and arguments as on the
# hosts) on the laptop for the two shares of the host HOST10, which was stopped
# on 24 December because of its load: knots18-06 (unfinished there) and knots19-06 (never
# started there). Each share is dealt out to 12 processes at the lowest priority.
# Output: found/lengths-laptop-2026-12-24/SHARE_partNN.csv (hits) and .log (summary).
# Usage (from the project folder): bash knot-tables/twist/all-lengths/run_share_on_laptop.sh
OUT=found/lengths-laptop-2026-12-24
for share in parts18/knots18-06 parts19/knots19-06; do
    tag=$(basename $share)
    echo "$(date +%T) starting $tag" >> $OUT/run.log
    zcat deploy-lengths/$share.csv.gz | split -n r/12 -d --filter="nice -n 19 ./knot-tables/jones-scan/target/release/row-all-lengths 1 5,6,7,8,9,10,11,13 5,7 > $OUT/${tag}_\$FILE.csv 2> $OUT/${tag}_\$FILE.log" - part
    echo "$(date +%T) finished $tag: $(cat $OUT/${tag}_part*.csv | grep -vc ',exact$') lines that are not exact unknot polynomials" >> $OUT/run.log
done
