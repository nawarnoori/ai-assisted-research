#!/bin/bash
# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# The remaining 19-crossing shares of the all-lengths test in two streams of 14 processes.
# Stream B (shares 10, 09, 08, 07) starts at once; stream A (02, 03, 04, 05) waits until
# the processes of share 01, started by run_19_on_laptop.sh, have ended.
# Usage (from the project folder): bash knot-tables/twist/all-lengths/run_19_streams.sh
OUT=found/lengths-laptop-2026-12-24
stream() {
    for n in "$@"; do
        tag=knots19-$n
        echo "$(date +%T) starting $tag" >> $OUT/run.log
        zcat deploy-lengths/parts19/$tag.csv.gz | split -n r/14 -d --filter="nice -n 19 ./knot-tables/jones-scan/target/release/row-all-lengths 1 5,6,7,8,9,10,11,13 5,7 > $OUT/${tag}_\$FILE.csv 2> $OUT/${tag}_\$FILE.log" - part
        echo "$(date +%T) finished $tag: $(cat $OUT/${tag}_part*.csv | grep -vc ',exact$') lines that are not exact unknot polynomials" >> $OUT/run.log
    done
}
stream 10 09 08 07 &
# (This wait never matched the processes of share 01, so stream A started at once; the
# three shares ran together for a while, which only made them slower.)
stream 02 03 04 05
wait
echo "$(date +%T) all 19-crossing shares done" >> $OUT/run.log
