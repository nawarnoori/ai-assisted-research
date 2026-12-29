#!/bin/bash
# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Runs the all-lengths test on the laptop for every share of the 19-crossing knots except
# share 06 (which run_share_on_laptop.sh does), with the faster row-all-lengths of
# 24 December. Each share is dealt out to 16 processes at the lowest priority.
# Output: found/lengths-laptop-2026-12-24/SHARE_partNN.csv and .log; progress in run.log.
# Usage (from the project folder): bash knot-tables/twist/all-lengths/run_19_on_laptop.sh
OUT=found/lengths-laptop-2026-12-24
for list in deploy-lengths/parts19/knots19-*.csv.gz; do
    tag=$(basename $list .csv.gz)
    [ "$tag" = knots19-06 ] && continue
    echo "$(date +%T) starting $tag" >> $OUT/run.log
    zcat $list | split -n r/16 -d --filter="nice -n 19 ./knot-tables/jones-scan/target/release/row-all-lengths 1 5,6,7,8,9,10,11,13 5,7 > $OUT/${tag}_\$FILE.csv 2> $OUT/${tag}_\$FILE.log" - part
    echo "$(date +%T) finished $tag: $(cat $OUT/${tag}_part*.csv | grep -vc ',exact$') lines that are not exact unknot polynomials" >> $OUT/run.log
done
