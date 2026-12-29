#!/usr/bin/env bash
# Runs all tests, in about 15 seconds on four cores after building. usage: tests/run.sh [THREADS]     (default 4)
# Builds the programs first if they are not there. All output goes to a temporary folder, which is removed at the end.
set -u
cd "$(dirname "$0")/.."
T=${1:-4}; bin=$PWD/bin; expected=$PWD/tests/expected.txt; bad=0
[ -x bin/merge ] || ./build.sh || exit 1
S=$(mktemp -d); trap 'rm -rf "$S"' EXIT
say() { if [ "$2" = 0 ]; then echo "ok      $1"; else echo "FAILED  $1"; bad=1; fi; }
fib() { local a=0 b=1 i; for ((i = 0; i < $1; i++)); do local c=$((a + b)); a=$b; b=$c; done; echo "$a"; }

g++ -O2 -march=native -std=c++20 tests/routes.cpp -o "$S/routes" || exit 1
"$S/routes" || bad=1

for r in 2 3 4 5 6 7 8; do
    "$bin/kappa" --rank $r --threads "$T" --out "$S/k$r" 2> /dev/null && "$bin/merge" "$S/k$r" > "$S/k$r.txt"; s=$?
    say "rank $r: the search for the largest |f| is complete" $s
    [ "$(awk '$1 == "all" {print $3}' "$S/k$r.txt")" = "$(fib $((r + 1)))" ]; say "rank $r: the largest |f| is F_$((r + 1)) = $(fib $((r + 1)))" $?
done
cmp -s <(awk '$1 == "finds" {print $3, $4, $5, $6}' "$expected") <(awk '$1 + 0 && NF == 4 {print $1, $2, $3, $4}' "$S/k8.txt" | sort -k1n -k2n)
say "rank 8: number of sets and largest |f| for each pair of class sizes as in the stored log of program E" $?

for r in 2 3 4 5 6 7; do
    "$bin/enumerate" --rank $r --threads "$T" --out "$S/e$r" 2> /dev/null && "$bin/merge" --different "$S/l$r" "$S/e$r" > "$S/e$r.txt"; s=$?
    [ $s = 0 ] && [ "$(wc -l < "$S/l$r")" = "$(awk -v r=$r '$1 == "different" && $2 == r {print $3}' "$expected")" ]
    say "rank $r: $(wc -l < "$S/l$r") different graphs, as stored" $?
    for mode in full largest; do
        "$bin/homology" --rank $r --mode $mode --threads "$T" --out "$S/h$r-$mode" 2> /dev/null && "$bin/merge" "$S/h$r-$mode" > "$S/h$r-$mode.txt"; s=$?
        if [ $mode = full ]; then found=$(awk '$1 == "all" {print $4, $6, $8}' "$S/h$r-$mode.txt"); want=$(awk -v r=$r '$1 == "largest_b" && $2 == r {print $3, $4, $5}' "$expected")
        else found=$(awk '$1 == "all" {print $4}' "$S/h$r-$mode.txt"); want=$(awk -v r=$r '$1 == "largest_b" && $2 == r {print $3}' "$expected"); fi
        [ $s = 0 ] && [ "$found" = "$want" ]; say "rank $r: homology, mode $mode: largest values $found, as stored" $?
    done
done
"$bin/homology" --exact "$S/h6-full" | tail -n 1 | grep -q " 0 with torsion, 0 different"; say "rank 6: the exact program confirms the printed graphs with the largest b" $?

# Stopping and carrying on: the output is cut in the middle of a block, and the rest is computed again.
"$bin/enumerate" --rank 6 --out "$S/whole" 2> /dev/null
head -c 100000 "$S/whole" > "$S/cut"
"$bin/merge" "$S/cut" > /dev/null; [ $? = 1 ]; say "merge refuses a file that was cut" $?
"$bin/enumerate" --rank 6 --out "$S/cut" 2> /dev/null
cmp -s <(sed 's/seconds=.*//' "$S/whole") <(sed 's/seconds=.*//' "$S/cut"); say "a run that is carried on after a cut gives the same file" $?

# Damaged input must be noticed.
refuse() { "$bin/merge" "${@:2}" > "$S/out"; [ $? = 1 ] && tail -n 1 "$S/out" | grep -q '^NOT COMPLETE'; say "merge refuses $1" $?; }
awk '/^G / && !d {$4 = $4 + 1; d = 1} {print}' "$S/whole" > "$S/x"; refuse "a file in which one number of one graph was changed" "$S/x"
awk '/^G / && !d {d = 1; next} {print}' "$S/whole" > "$S/x"; refuse "a file in which one graph was deleted" "$S/x"
awk '/^end / && !d {d = 1; b = ""; next} {b = b $0 "\n"} /^end / {printf "%s", b; b = ""}' "$S/whole" > "$S/x"; refuse "a file in which one part is missing" "$S/x"
refuse "a file that is given twice" "$S/whole" "$S/whole"
refuse "files of two searches" "$S/k5" "$S/k6"
"$bin/merge" "$S/whole" > /dev/null; say "merge accepts the undamaged file" $?

"$bin/check-picture" --zigzag 12 > "$S/z"; s=$?; grep -q "f = -144 \|f = 144 " "$S/z" && [ $s = 0 ]; say "check-picture: zigzag with 12 leaves has |f| = F_12 = 144 and passes all cases" $?
echo 'hexagon T: 0-1 0-2 0-3 ; H: 1-2 2-3 1-3' | "$bin/check-picture" > /dev/null; say "check-picture: hexagon" $?
echo 'not a tree T: 0-1 0-2 1-2 ; H: 1-2' | "$bin/check-picture" > /dev/null; [ $? = 1 ]; say "check-picture refuses a graph T with a circle" $?
echo; [ $bad = 0 ] && echo "ALL TESTS PASSED" || echo "SOME TESTS FAILED"
exit $bad
