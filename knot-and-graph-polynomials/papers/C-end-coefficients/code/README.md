# Programs of the paper on end coefficients

All commands are meant to be run inside the folder that is named, unless the text says otherwise. The section numbers are those of version n, which are the same as in versions k, l and m. The first line of each program says which result uses it, by the name of the label in `paper.tex` (for example `prop:values`).

## Ranks 2 to 6 (Section 9.5, Proposition 9.22)

| Folder | What it does | Runs that are recorded |
|---|---|---|
| `kappa-first/` (Rust) | exhaustive search; the fixed class is the larger one; recognises circle graphs by a representation by chords or by Naji's equations | r = 2 to 6: `results/T3c_kappa_rank*.out` |
| `kappa-second/` (Rust) | exhaustive search; the fixed class is the smaller one; recognises circle graphs by an exhaustive search for chords | r = 2 to 6: `results/T3d_rank*.out` |
| `kappa-small-rank/` (Python) | `rank_search.py` with `circle_test.py` (needs SageMath) for r = 3 and 4; `chord_check.py` for r = 3 | no output is stored; `verify.py` repeats ranks 1 to 4 with its own search |

To build and run a Rust program (no packages are downloaded):

    cd kappa-first          # or kappa-second
    cargo build --release --offline
    ./target/release/t3c_kappa 5 7 2     # or t3d_kappa; rank, smallest |f| to print, number of threads

For r = 5 this takes 14 seconds with the first program and 6 seconds with the second, on two threads. For r = 6 (arguments `6 11 6`) the first took 53 minutes
and the second 21 minutes, on six threads. The last line printed is the distribution of |f|; its largest entry is κ(r).
Both programs were built again from these copies on 24 December 2026 and run for r = 5. The results were the recorded ones. The runs for r = 6 were not repeated.

## Programs for r = 7

| Folder | What it is |
|---|---|
| `kappa-seven-A/` (Rust) | program A of the paper, with the error corrected. `before-fix/search.rs` is the file with which the run in `results/` was made. `results/merge-rank7.txt` is the summary. `results-corrected/` is the output of the corrected program for all parts of r = 7, made by referee O (1.125 core-hours), with the summary and the commands |
| `kappa-seven-A-naji/` (Rust) | the later version without the error, which uses Naji's equations. `results-rank7/` is its output for r = 7 |
| `kappa-seven-B/` (C++) | program B of the paper (`N_second.cpp`), the graphs it found for r = 7, and the log of the tests (`N_tests.txt`). `O_programB_rank3.txt` is the output for r = 3, made by referee O |
| `rule-test/` (C++) | a program of referee O which lists the reduced graphs without any of the rules (i) to (vii), and its output for r = 3, 4 and 5 |

To build and run program A for r = 7 (about one core-hour), and for r = 6 (under a minute; put 6 for 7):

    cd kappa-seven-A
    cargo build --release --offline
    ./target/release/kappa7 7 0 end 1 out.txt
    python3 -I merge.py 7 9041 out.txt          # r = 6 has 1985 parts

To build and run program B for r = 7 (about 3.4 core-hours; the numbers are r, the smallest |f| to print and the number of threads):

    cd kappa-seven-B
    g++ -O2 -march=native -pthread N_second.cpp -o second
    ./second 7 14 4 out.txt

`N_build_tests.sh` is included only as a record; it needs a changed copy of program A that is not here.

## Programs C, D and E (r up to 9)

| Folder | What it is |
|---|---|
| `kappa-list-C/` (C++) | program C of the paper (`Q_list.cpp` with `Q_graph.hpp`), its lists for r = 3 to 6, r = 8 (absolute value of f at least 22) and r = 9 (smaller class 16, absolute value of f at least 35), and the logs. In the list for r = 9 a graph can occur several times, because each part prints its own graphs |
| `kappa-list-D/` (C++) | program D of the paper (`R_polygon.cpp` with `R_canon.hpp`), its lists for r = 8 and r = 9, the log, and `R_convert.cpp`, which writes a list of program C in the form of program D. `R_collect.sh` and `R_collect.txt` are the comparison that the author of D made; the script expects folders which are not here |
| `kappa-list-E/` (C++) | program E of the paper (`S_gen.cpp`), written by referee S after reading C and D. It uses the same chord model as D, with a different search, its own test for isomorphism and its own computation of f. `S_gen_rank9.log` holds the logs of all 144 parts for r = 9, `S_gen_rank9_from35.txt` the graphs with absolute value of f at least 35, and `S_gen_rank9_sizes.txt` the largest value and the number of sets X for each pair of class sizes. `E_rank8.log` and `E_rank8_from22.txt` are a complete run for r = 8, made by the writer of the paper with `E_run8.sh` |

Program C needs the header files of the Boost library. To build and run it for r = 7 (about 1.5 minutes; the numbers are r, the largest class size 2r-1, the part and the number of parts):

    cd kappa-list-C
    g++ -O3 -march=native -std=c++20 Q_list.cpp -o Q_list
    ./Q_list 7 13 0 1

The recorded runs are, for every part P from 0 to 63 (about 35 minutes and 2 hours of processor time):

    Q_MINF=22 ./Q_list 8 15 P 64
    Q_MINF=35 ./Q_list 9 17 P 64 16 16

To build program D and run it (the numbers are r and the size n of the smaller class, then the part and the number of parts):

    cd kappa-list-D
    g++ -O3 -march=native -std=c++20 R_polygon.cpp -o R_polygon
    g++ -O3 -march=native -std=c++20 R_convert.cpp -o R_convert
    ./R_polygon 7 13
    R_MINF=22 ./R_polygon 8 N            # N from 8 to 15
    R_MINF=35 ./R_polygon 9 N            # N from 9 to 15
    R_MINF=35 ./R_polygon 9 N P 24       # N = 16 and 17, P from 0 to 23

To build program E and run it (the numbers are r, the size n of the smaller class, the smallest |f| to print, the part and the number of parts):

    cd kappa-list-E
    g++ -O3 -march=native -std=c++20 S_gen.cpp -o S_gen
    ./S_gen fast 7 13 0 0 1
    ./S_gen brute 4 8 0 0 1    # second mode, which tests most conditions only at the end; n may go up to 2r
    ./E_run8.sh                # r = 8, under 3 minutes of processor time; writes over the stored files for r = 8
    ./S_run9.sh                # r = 9, about 1.1 core-hours; writes to a new folder r9

The lines that E prints have the form of those of C, so `R_convert q` reads them. Each part prints its own graphs, so a graph can occur several times.

The complete list for r = 7 (43,032 graphs) is not stored. The command `./Q_list 7 13 0 1 > list7.txt` above makes it. A rerun takes about 80 seconds with C, and under 20 seconds of processor time with D or with E.

A graph with several components can be printed with two different pairs of class sizes. So lists are compared by rank, |f| and canonical form.
`verify.py` builds all three programs and runs them completely for r = 2 to 7.

## Ranks 9 and 10 with program C, rank 10 with program E

| File | What it is |
|---|---|
| `kappa-list-C/Q_largest_by_sizes.txt` | the largest absolute value of f for each pair of class sizes, ranks 3 to 8; read by `exponential-bound/D14_numbers.py` and compared by `verify.py` with the complete runs |
| `kappa-list-C/Q2_list_filter.cpp` with `Q2_graph.hpp` | program C with the two more conditions of Section 9.8 (switched on by `Q_FILTER=1`) |
| `kappa-list-C/Q2_rank9.log`, `Q2_rank9_from35.txt` | logs of all parts for r = 9, and the 155 graphs with absolute value of f at least 35 |
| `kappa-list-C/Q2_rank10_17_18_19.log`, `Q2_rank10_17_from50.txt`, `Q2_rank10_18_from50.txt`, `Q2_rank10_19_19_from50.txt` | logs and graphs with absolute value of f at least 50 for r = 10 |
| `kappa-list-E/W_gen.cpp` | program E with larger arrays (up to 19 chords); nothing else is changed |
| `kappa-list-E/W_rank10_10to18.log`, `W_rank10_17_from50.txt`, `W_rank10_18_from50.txt` | logs and graphs for r = 10. Smaller classes 10 to 16 have no graph with 50 or more |

Commands for r = 10 (processor time: C about 30 hours for class 17, 9 hours for 18, 0.7 hours for 19; E about 9 hours for 10 to 18):

    cd kappa-list-C
    g++ -O3 -march=native -std=c++20 Q2_list_filter.cpp -o Q2_list_filter
    Q_FILTER=1 Q_MINF=50 ./Q2_list_filter 10 19 P 512 N N      # N = 17, 18 (P from 0 to 511); N = 19 with 64 parts
    cd ../kappa-list-E
    g++ -O3 -march=native -std=c++20 W_gen.cpp -o W_gen
    ./W_gen fast 10 N 50 P PARTS                               # PARTS = 10 for N = 10 to 16, 20 for 17, 40 for 18
    ./W_gen fast 10 19 50 P 80                                 # classes 19, 19: 24.7 hours; W13_run.sh runs all parts

The logs and graphs of the last command are `kappa-list-E/W13_rank10_19.log` and `W13_rank10_19_19_from50.txt`.

## Extension programs F and G (ranks 10 to 12)

| File in `kappa-extend/` | What it is |
|---|---|
| `W_extend.cpp` | program F: all chord diagrams of a graph are kept, a vertex is added by drawing a chord |
| `Q2_extend.cpp`, `Q2_graph.hpp` | program G, corrected: vertices are added with all sets of neighbours, Naji's equations |
| `Q2_extend_before_fix.cpp`, `Q2_fix_test.sh`, `G_fix_test_before.txt`, `G_fix_test_after.txt`, `W_disconnected.py` | the version of G with the error, the test for it, and the output of the test for both versions |
| `W_critical.sh`, `W_critical.txt`, `W_ext/` | the 17 runs of F, their last lines, and their outputs |
| `Q2_fixed_runs.sh`, `Q2_fixed_runs.txt`, `G_runs.txt` | the 23 runs of the corrected G, a summary, and all outputs |
| `Q2_largest_by_sizes_to9.txt`, `Q2_bounds_*.txt` | tables of upper bounds that G reads. `verify.py` tests that they are not too small |
| `W_ext_tests.sh`, `W_tests_rank*.txt` | comparisons of F and G with the complete lists for ranks 6, 7 and 8, with the runs that were stopped |
| `W_sets.cpp`, `W_chain.py`, `W_bounds.py` | the referee's comparison of lists, and the bounds |
| `lists/` | the complete lists for ranks 2 to 6, and `W_rank9_from33.txt` (rank 9: all graphs with 35 or more, and with 33 or 34 those whose smaller class has at most 15 vertices) |

    cd kappa-extend
    g++ -O3 -march=native -std=c++20 -fopenmp W_extend.cpp -o W_extend
    g++ -O3 -march=native -std=c++20 Q2_extend.cpp -o Q2_extend
    E=../kappa-list-E; C=../kappa-list-C
    # kappa(12): rank 11, classes 20,20 and 20,21, |f| >= 117, second way; F takes under 15 seconds, G about 15 minutes
    ./W_extend g1 11 20 20 117 55 72 $E/S_gen_rank9_from35.txt $C/Q_list_rank8_from22.txt
    ./W_extend g1 11 20 21 117 55 72 $E/S_gen_rank9_from35.txt $C/Q_list_rank8_from22.txt
    Q_FROM_G1=1 ./Q2_extend 11 20 20 117 Q2_bounds_to10.txt $E/S_gen_rank9_from35.txt $C/Q_list_rank8_from22.txt
    Q_FROM_G1=1 ./Q2_extend 11 20 21 117 Q2_bounds_to10.txt $E/S_gen_rank9_from35.txt $C/Q_list_rank8_from22.txt

The first four numbers are the rank, the two class sizes and the smallest |f|; for F two proved bounds for |f(G_1)| and |f(G_2)| follow. The other runs of F are in `W_critical.sh` and those of G in `Q2_fixed_runs.sh`; both scripts are records and expect all lists in one folder.
The recorded runs of G read the longer list `Q2_rank9_from20.txt` (6.5 MB), which is not included (see `../LARGE-FILES.md`). The runs of F take from under a second to 102 seconds each; all runs of G take about 1.1 hours together.

## Program W: direct searches up to rank 12 (Theorem 9.29 and Remark 9.30)

The folder is `kappa-direct/`. The program was written by a referee for the independent repetition of the argument for κ(13) = 377. `METHOD.md` explains it and says what it relies on.

| File | What it is |
|---|---|
| `W_direct.cpp` | program W. Arguments: rank, size of the smaller class, smallest absolute value of f to print, part, number of parts |
| `W_queue.sh`, `W_collect.py` | all runs for ranks 10 to 12, and their sums with a comparison with the logs of program E |
| `W_chain13.py` | the bounds for κ(r), r ≤ 13, from the lists |
| `W_lists.py`, `W_random.py` | a second computation of the rank and of f for printed graphs, and the comparison with a stored list |
| `W_zigzag.py` | the lower bound: pairs of zigzag triangulations |
| `results/parts-summary.txt` | for each of the 780 parts: the numbers of sets, the largest absolute value of f, the numbers of trees, and the processor time in seconds |
| `results/collect.txt`, `all_sizes.txt`, `chain_all.txt`, `zigzag.txt`, `random.txt` | outputs of the scripts. `all_sizes.txt` has the sums for ranks 2 to 12: rank, both class sizes, number of sets, largest absolute value of f |
| `results/L*`, `results/cmp_*` | the graphs with large absolute value of f that W found, one for each isomorphism class (rank 8 from 22, rank 9 from 33, rank 10 from 50, rank 12 from 176), and the comparisons with the lists of programs C and E |
| `results/F_*.log` | runs of program F on the graphs which W found. The first line of each names the rank, the classes and the smallest absolute value of f |
| `results/done-ranks2to8.txt`, `done-rank9.txt` | last lines of the runs for ranks 2 to 9, each in one part |

    cd kappa-direct
    g++ -O3 -march=native -std=c++20 W_direct.cpp -o W_direct
    ./W_direct 9 16 35 0 1                                     # 3 seconds; r = 9 with all sizes takes 92 seconds
    ./W_queue.sh                                               # 9.6 core-hours; writes to the new folder W_out
    python3 W_collect.py                                       # run it in this folder
    python3 W_chain13.py all results/all_sizes.txt
    python3 W_zigzag.py
    for n in 8 9 10 11 12 13 14 15; do ./W_direct 8 $n 22 0 1; done > rank8.txt
    python3 W_lists.py 22 0 rank8.txt -- ../kappa-list-E/E_rank8_from22.txt      # the comparison for r = 8

The outputs of the parts with all printed graphs (291 MB) are not included, see `../LARGE-FILES.md`.

## Homology of the independence complexes up to rank 8 (Section 9.10, Theorem 9.35)

The programs are in `homology/`.

| File | What it is |
|---|---|
| `D11_homology.cpp` | reduces the boundary matrices over the integers and modulo 2 and 3; reads lists of program C. `verify.py` builds and runs it |
| `D9_list.cpp`, `D9_homology.hpp` | program C with the first program for the homology, which deletes vertices |
| `D11_full.cpp`, `D11_cells.hpp` | program C with the second program for vertex deletion |
| `D11_full_ranks2to7_and_8.txt` | output of `D11_full`: ranks 2 to 7 run by the writer of version f, rank 8 (two parts) run by the referee |
| `summary_2to7.txt`, `summary_8.txt` | totals of the first program |
| `tally_rank8.txt`, `compare_2to6.txt`, `compare_7and8.txt` | the referee's comparisons of the programs |

To build and run (rank 7 takes about 45 seconds with `D11_full`):

    cd homology
    g++ -O3 -march=native -std=c++20 D11_full.cpp -o D11_full
    ./D11_full 7 13 0 1
    g++ -O3 -march=native -std=c++20 D11_homology.cpp -o D11_homology
    ./D11_homology 0 2 3 < LIST_OF_PROGRAM_C

The outputs for single graphs of ranks 7 and 8 are not included.

## Homology for ranks 9 and 10 (Theorem 9.35)

The folder is `homology-ranks-9-10/`.

| File | What it is |
|---|---|
| `src/`, `build.sh` | `betti9`: the search of program E, with the homology of every graph found, by deleting vertices. `build.sh` builds it as a static program in a container; the plain command is below |
| `merge.sh`, `merge.py` | add up the outputs of all processes, check that every part is there once, and check the printed graphs again |
| `rank9/`, `rank10-size18/` | the complete outputs and the summaries `merge.txt` |
| `checks/` | comparisons with programs C, D and E and with the earlier lists |
| `referee/` | the referee's programs, which share no code with `betti9` except where a header says so, and their outputs |

    cd homology-ranks-9-10
    g++ -O3 -march=native -std=c++20 -pthread src/betti9.cpp -o betti9
    seq 0 9 | xargs -P 10 -I{} ./betti9 run 9 all {} 10 rank9/betti9-p{}.txt             # 0.9 core-hours
    ./merge.sh 9 all rank9/betti9-p*.txt > rank9/merge.txt
    seq 0 9 | xargs -P 10 -I{} ./betti9 run 10 18 {} 10 rank10-size18/betti9-p{}.txt     # 3.9 core-hours
    ./merge.sh 10 18 rank10-size18/betti9-p*.txt > rank10-size18/merge.txt
    python3 referee/D17_bounds.py ../..                                                  # the bounds 37, 63 and those for rank 11

Finished parts are left out when `betti9` is started again, so use new file names for a repetition. Isomorphic graphs can be found several times, so the numbers of graphs in `merge.txt` are larger than the numbers of different graphs, 986,286 and 12,905,638, which are in `referee/results/D17_compare_rank*.out`.

## Homology for rank 11 with a smaller class of 20 vertices (Theorem 9.35, genus 12)

The folder is `homology-rank-11/`. Two searches of different kinds list the graphs. One is a faster version of program C (trees, paths and a test for planarity). The other is a faster version of program E (systems of chords, no test for planarity).

| File | What it is |
|---|---|
| `src/D22_C.cpp` | the faster version of program C, made by `D22_make_C.py` from `kappa-list-C/Q2_list_filter.cpp`. The changes are listed in `D22_make_C.py`. With `D22_OLD=1` it uses the original steps |
| `src/D22_planar.hpp`, `src/D22_planar_test.cpp` | its test for planarity, and the comparison of this test with the Boost library; output `results/planar_test.out` |
| `circle-graphs/` | the faster version of program E: copies of the files that were used from a package of this project. `PRUNING-RULES.md` has its additional rules with short proofs; the full proofs are in the supplement of the paper |
| `src/D22_E.cpp`, `src/D22_hook.hpp`, `src/D22_merge.cpp` | the search of `circle-graphs/` with the output routine that is also used for C; this routine, with the upper bound for b; the comparison of the two lists |
| `src/D22_trees.cpp`, `src/D22_prefilter.py` | the trees with 21 points, and the 13,580 of them which pass the first of the two more conditions (`results/trees11-21`) |
| `src/D22_run.sh` | both searches and the comparison |
| `src/D22_bounds.py` | the bounds 63 and 105; output `results/D22_bounds.out` |
| `src/D22_exact.cpp` | integral homology of given graphs |
| `results/package-run/` | first run of the faster version of E, with the largest b: output, summary, log |
| `results/logC.txt`, `logE.txt`, `run.log`, `summary.txt`, `compare.txt` | logs of all parts of the run for the comparison, put together into one file for each program, and the result of the comparison |
| `results/sample-unchanged-C.txt` | the unchanged search of program C on the first 200 trees of `trees11-21`, which are in a random order, with a limit of 500 seconds each: tree, time, steps, and, if there are any, the number of graphs found. Four trees were not finished |
| `results/compare-rank9.txt` | the comparison of the two faster versions for rank 9 and a smaller class of 16 vertices |
| `results/D22_large.out`, `D22_largest_and_open.out`, `exact-all-printed.out` | integral homology of the graphs with b at least 100, of these and further graphs of special interest, and of all graphs which the first run printed |
| `results/D11-largest-and-open.txt` | the same graphs as in `D22_largest_and_open.out` with `homology/D11_homology.cpp` |

The lines `T` in the logs hold the part, the two class sizes, the number of graphs found, the number of different graphs in the part, and the largest upper bound for b. In `logE.txt` this bound was not computed and is 0.

    cd homology-rank-11
    src/D22_run.sh OUT          # 12.7 core-hours for C and 4.2 for E; writes about 5 GB to the new folder OUT
    g++ -O3 -march=native -std=c++20 -pthread circle-graphs/src/homology.cpp -o homology
    g++ -O3 -march=native -std=c++20 -pthread circle-graphs/src/merge.cpp -o merge
    ./homology --rank 11 --sizes 20 --mode largest --parts 4096 --threads 8 --out h11.txt     # 4.2 core-hours
    ./merge h11.txt
    python3 -I src/D22_bounds.py ../..

## The bound with the constant 1.677 (Theorem 9.18 and Appendix A)

The folder is `exponential-bound/`. The programs test the proof; the proof does not depend on them.

| File | What it is |
|---|---|
| `D14_cases.cpp` | the referee's test: finds the case which applies to a picture and checks the formula for f, the losses and the sum. `D13_cases.cpp` is its earlier version for a weaker bound |
| `D14_sum.py`, `D14_numbers.py` | the sums of the counts, and the arithmetic of the inequalities and of Remark A.3 |
| `D12b_check.py`, `D12_check.py`, `D12b_leads.py` | the test programs of the author of the proof, with other code |
| `results/` | the outputs; `D14_total.out` has the sums, among them the 12,469,919 pictures |

    cd exponential-bound
    g++ -O2 -std=c++17 D14_cases.cpp -o D14_cases
    ./D14_cases exh 7 0 1          # all pictures with 7 points
    ./D14_cases random 1 100000 5 14
    python3 D14_numbers.py

The program was rebuilt from this copy. Its output for `all 6` has one line more than the stored output of an earlier version, and the same numbers.

## The exception and the fans in Remark A.4 and Proposition A.5

The folder is `golden-ratio/`.

| File | What it is |
|---|---|
| `D16_mc.cpp`, `D16_run.sh`, `D16_sum.py` | the first program, which found no exception among 3,771,485 planar pictures; sums in `results/D16_summary.out`. This file gives 3,771,456; the 29 zigzag pictures were tested in addition |
| `D19_check.cpp`, `D19_rank8.sh` | the second program, which tests the complete lists for ranks 7 and 8 |
| `results/D19_exhaustive.txt` | the outputs of `D19_check exh N FIRST STEP` for the trees with up to 10 points, one after the other |
| `X_c_fans.py`, `X_c_exception.py` | the final referee's checks of the fans with 5 to 11 leaves and of the exception for rank 8, with separate code |
| `D18_fan_check.py` | a check of the formula of Proposition A.5 and of the two terms in its proof |
| `D19_verify.py` | a check of the exceptions with separate code, which also draws them by chords |
| `D19_counterexample_rank8_rows.txt`, `D19_counterexamples_*.txt` | the exception for rank 8, and those found for rank 9 |

    cd golden-ratio
    python3 D19_verify.py D19_counterexample_rank8_rows.txt

`verify.py` in the main folder checks the exception for rank 8 again with its own code.

## Comparison with known bounds (Section 2)

`known-bounds/decycling.py` compares the rank with the least number of vertices whose removal leaves a forest, for the complete lists of ranks 2 to 6. The output is `decycling.txt`.

## Check sums

`SHA256SUMS` holds a check sum for every file in this folder, and `verify.py` tests them. After a deliberate change of a file run `./make_checksums.sh`.

## Knots and links with few crossings (Section 10)

The folder is `knot-tables/`. The tables of knots and links themselves are not included. The programs in `first-set/` and `second-set/` need the Python module `regina` (set `REGINA_PATH` to its folder if it is not installed); their outputs are the text files next to them. `conjecture_end_coefficients_by_defect.txt` was made by `census_statistics.rs` and `ends_table.py` from Jones polynomials of the prime knots with at most 19 crossings.

## The table of links (Theorem B, Section 7)

The folder is `link-table/`. The table `links.txt` is not included, because it was made by other people; the section "Public tables that are not included" of the README of the paper says how to make it. It has one line for each of the 1424 prime links with 2 to 11 crossings in the table LinkInfo, and one for the knot 12n_814: name, crossing number, number of components, alternating or not, planar diagram code. `extract_links.py` made it from the two csv files in the Python package `database_knotinfo`, version of 16 December 2026. The data were made by the authors of LinkInfo and KnotInfo, not by this project. `verify.py` reads the file if it is there and computes everything else itself.
