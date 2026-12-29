#!/usr/bin/env bash
# Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
# Build and run: see README.md of the folder code.
# The extension runs that kappa(11) and kappa(12) need, with W_extend and the lists of program E (S_gen) at rank 9 and program C at rank 8, which contain rank 9 |f| >= 35 and rank 8 |f| >= 22.
cd "$(dirname "$0")"; export OMP_NUM_THREADS=${1:-1}; LL="S_gen_rank9_from35.txt Q_list_rank8_from22.txt"
run() { f=W_out/ext/$1-r$2-$3-$4-t$5; tail -n 1 $f.txt 2>/dev/null | grep -q ^end || nice -n 19 ./W_bin/W_extend "$@" $LL $X > $f.txt 2> $f.log; echo "$(basename $f): $(tail -n 1 $f.log) | $(tail -n 1 $f.txt)"; }
run g2 10 18 18 73 34 72
run g2 10 19 19 73 34 72
run g2 10 18 19 73 34 72
run g1 11 20 20 117 55 72
run g1 11 20 21 117 55 72
# m(10,17) <= 58. W_rank9_from33.txt: S_gen_rank9_from35.txt together with the complete list for smaller class 15 and |f| >= 30 (W_gen); smaller classes up to 14 have |f| <= 29.
LL="W_rank9_from33.txt Q_list_rank8_from22.txt"
run g2 10 17 17 59 26 34
run g2 10 17 18 59 26 34
run g2 10 17 19 59 26 34
# Second routes: m(10,18) <= 68 from G1 (rank <= 8, |f| >= 27), and rank 11 from G2 with the list of W_gen for rank 10, smaller class 18, |f| >= 50.
LL="S_gen_rank9_from35.txt Q_list_rank8_from22.txt"
run g1 10 18 18 69 34 42
run g1 10 18 19 69 34 42
LL="W_rank10_18_from50.txt S_gen_rank9_from35.txt Q_list_rank8_from22.txt"
run g2 11 20 20 117 55 72
run g2 11 20 21 117 55 72
# Beyond the task: the runs for kappa(13). m(11,19) <= 94 (rank 10, |f| >= 53, smaller class at most 17), then rank 12 from G1 (rank 10, |f| >= 73).
LL="W_rank10_17_from50.txt S_gen_rank9_from35.txt Q_list_rank8_from22.txt"
run g2 11 19 19 95 42 58
run g2 11 19 20 95 42 58
run g2 11 19 21 95 42 58
LL="W_out/ext/g2-r10-19-19-t73.txt W_rank10_18_from50.txt S_gen_rank9_from35.txt"
run g1 12 22 22 189 89 116
run g1 12 22 23 189 89 116
