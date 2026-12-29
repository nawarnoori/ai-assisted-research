#!/bin/bash
# Paper A uses this for test (d), Montesinos knots. How to run it: see README.md of the paper folder.
# Single powers of t modulo 2 and 3 among Montesinos knots: runs montesinos-scan with the
# moduli 2 and 3 for 3 to 6 tangles and at most CROSSINGS crossings, keeps the `term`
# lines (V = t^k modulo m, k not 0; one line per modulus, power and crossing number) in
# montesinos/out/terms_2_3_uptoCROSSINGS.csv and the count of knots for 2 and for 3 in the log.
# Usage (from knot-tables): bash montesinos/run_terms_2_3.sh CROSSINGS WORKERS
cd "$(dirname "$0")/.."
N=$1; W=${2:-6}
for t in 3 4 5 6; do
    timeout 10800 nice -n 10 ./jones-scan/target/release/montesinos-scan $W $t $N 3 2 3 2>> montesinos/out/terms_2_3_upto$N.log > montesinos/out/terms_2_3_upto${N}_t$t.raw
    echo "$(date +%H:%M:%S) $t tangles up to $N: $(grep -c '^term' montesinos/out/terms_2_3_upto${N}_t$t.raw) term lines, $(grep -c '^2,' montesinos/out/terms_2_3_upto${N}_t$t.raw) lines for 2, $(grep -c '^3,' montesinos/out/terms_2_3_upto${N}_t$t.raw) lines for 3" >> montesinos/out/terms_2_3_upto$N.log
done
cat montesinos/out/terms_2_3_upto${N}_t*.raw | grep '^term' | sort -t, -k2n -k3n -k4n > montesinos/out/terms_2_3_upto$N.csv
awk -F, '{print "modulo "$2", power "$3}' montesinos/out/terms_2_3_upto$N.csv | sort | uniq -c > ../check-outputs/montesinos_single_terms_modulo_2_3_upto$N.txt
