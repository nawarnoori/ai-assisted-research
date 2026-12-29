#!/bin/bash
# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Runs row-all-lengths on every prime knot up to 16 crossings: for each crossing it decides,
# for rows of every length at once, whether the twisted knot has Jones polynomial 1 modulo
# 5, 6, 7, 8, 9, 10, 11 or 13, or a single power of t modulo 5 or 7. Six processes at the
# lowest priority on cores 14 to 21. Output: twist/all-lengths/upto16_partNN.csv and .log.
# Usage (from knot-tables): bash twist/all-lengths/run_upto16.sh
echo "$(date +%T) starting"
taskset -c 14-21 split -n r/6 -d --filter="nice -n 19 ./jones-scan/target/release/row-all-lengths 1 5,6,7,8,9,10,11,13 5,7 > twist/all-lengths/upto16_\$FILE.csv 2> twist/all-lengths/upto16_\$FILE.log" twist/anchored/seeds_all_upto16.csv part
echo "$(date +%T) finished"
