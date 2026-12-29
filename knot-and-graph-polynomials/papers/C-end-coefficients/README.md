# Extreme coefficients of the Jones polynomial of links whose crossing number is close to the span

Paper C, preprint of 29 December 2026.

The paper is `paper-C-draft-2026-12-27n.pdf` (62 pages), its source is `paper.tex`. The supplement is `supplement-search-rules.pdf` (5 pages), its source is `supplement/search-rules.tex`; it proves the rules by which two of the search programs give up a case.

## What the paper claims

- Let c be the crossing number of a non-split link and d the difference of c and the span of its Jones polynomial. If d ≤ 3, the first or the last coefficient is ±1. If d = 2 and the link has μ components, the other one is at most min(⌊(c+μ−3)/3⌋, ⌊(c−2)/2⌋) in absolute value, so at most ⌊(c−2)/3⌋ for knots. The paper says for which c and μ this is attained.
- For a connected diagram of genus g (the Turaev genus) the two potential end coefficients of the Jones polynomial have absolute value at most κ(g). κ(g) is the largest value of a signed count of independent sets over bipartite circle graphs of rank g.
- κ(g) is at least the Fibonacci number F_(g+1). The diagrams for this are made by a construction of Bae and Morton. For every g there is a knot with d ≤ g whose Jones polynomial has the end coefficients (−1)^g F_(g+1) and 1. Equality is proved by hand for g ≤ 5 and by exhaustive computation for 6 ≤ g ≤ 13 (Theorem 9.29 for g = 11, 12 and 13). It is a conjecture for all g. The argument for g = 13 was repeated independently with a new program, W; Remark 9.30 describes this and says which values rest on that program alone.
- κ(g) ≤ (1677/2104)·1.677^g for all g ≥ 1. The complete proof is in Theorem 9.18 and Appendix A, and it needs no search by computer.
- The total rank of each potential extreme Khovanov homology group is at most ½(1.6956…)^(g+1), and at most F_(g+1) for g ≤ 12 (by computation from g = 6 on; for g = 12 this rests on a search whose rules are proved in the supplement). For g ≤ 9 the groups over the integers are free, by computation.

The renamed symbols are in `CONTENT-MAP.md`. Version k was read by two referees, and version l by a second reader (R21). The few changes of versions m and n have been read only by the agent that made them.

## Compile

    ./compile.sh

This needs Docker with the image `texlive/texlive:latest-small`. It makes the paper and the supplement, in this order, because the supplement reads the numbers of the paper. Any recent TeX Live with `pdflatex` also works: run it three times for each file, with the output folder `build`.

## Verify

    python3 verify.py                       # about 11 minutes; Python 3.12 or later, g++ and the Boost header files
    KNOT_TABLES=FOLDER python3 verify.py    # the same, and the statements on the tables of prime knots; see LARGE-FILES.md

The last line must be `ALL CHECKS PASSED`. The script skips a check when a public table that it needs is missing, and says so in one line. With the tables of prime knots, the counts of lines marked `ok` are:

- without `links.txt`: 309, and 5 checks are skipped;
- with `links.txt`: 314, and none is skipped.

`verify-output.txt` is the output of the second form with `links.txt` in place, made in this folder with the following command, where `TABLES` is the full path of the folder with the tables. Warnings of the compiler were removed from it.

    docker run --rm --network none --memory 4g -e KNOT_TABLES=/tables -v TABLES:/tables:ro -v "$PWD":/paper:ro sagemath/sagemath:latest "sage -python /paper/verify.py"

`verify.py --write` writes the generated tables into `paper.tex`. The script repeats the complete searches up to rank 7. For higher ranks it reads the stored outputs and tests them.
It compares with the text of the paper the generated tables, the constants of Theorem 9.18 and Remark A.3, and the counts in its list `SAYS`. For other large numbers it tests only that they occur in the text. The remaining numbers were compared by hand.

The final referee put 14 deliberate faults into copies of the folder, and five of them were not found by the script of version h. The present script finds all five: a changed line of `Q_largest_by_sizes.txt`, a changed ζ in Theorem 9.18, a changed threshold in Table 4, a changed limit in Remark A.3, and a line deleted from a stored list. They were put into one copy together, and each is reported by a check of its own.

For version j three faults were put into the new numbers in one copy, with the check sums made again: the number 119,092,460 in the text changed to 119,092,640, the value 110 in the last row of Table 3 changed to 112, and one bound 110 in `code/homology-rank-11/results/logC.txt` changed to 117. Each is reported by a check of its own.

For version k three more were tried in the same way: m(11,19) = 89 in Remark 9.30 changed to 88, the value 178 in the last row of Table 3 changed to 177, and one pair of class sizes changed in `code/kappa-direct/results/parts-summary.txt`. Each is reported by a check of its own.

New in the script since version l: Theorem B with the number of components on 1424 links of the table LinkInfo (see the next section), on random closed braids and on the Montesinos links of Section 7; Lemma 6.4 on the same diagrams; both ends of the diagrams D′ for g ≤ 10; the exponents in Manchón's Theorem 9.

## Public tables that are not included

**1. The tables LinkInfo and KnotInfo**, by C. Livingston and A. H. Moore. The script reads an extract of them, `links.txt`, with 1424 links and one knot.

- How they are cited: C. Livingston, A. H. Moore, *LinkInfo: Table of Link Invariants* and *KnotInfo: Table of Knot Invariants*; LinkInfo is in the references of the paper.
- Where to download them: the Python package `database_knotinfo`, https://github.com/soehms/database_knotinfo. We used the version of 16 December 2026. The package states the licence GPL, so we do not include the extract here.
- How to make the extract: `python3 code/link-table/extract_links.py FOLDER_WITH_THE_TWO_CSV_FILES > links.txt`.
- Where to put it: `code/link-table/links.txt`. The SHA-256 checksum of our file is `c636ca370b623fed33d000a70713fdf2b7753744343809f16d8ce7356ed30428`.
- Which checks then run: Theorem B with the number of components on the links with at most 11 crossings; the pairs (μ, c) for which a link of the table attains the bound; the non-alternating links with at most 7 crossings; the number of links that the paper prints; and the knot 12n_814.

**2. The tables of prime knots with at most 12 crossings**, from the census of B. Burton.

- How they are cited: B. A. Burton, *The next 350 million knots*, SoCG 2020, LIPIcs vol. 164, pp. 25:1–25:17.
- Where to download them: https://people.smp.uq.edu.au/BenjaminBurton/knots/, the archive `all_3-12.tar.bz2`.
- Where to put them: unpack the archive to `csv/3-12/` in any folder, and give this folder to `verify.py` as `KNOT_TABLES`.
- Which checks then run: the statements on the prime knots with at most 12 crossings. They also need the program Regina.

## Programs of the referees

`programs/` holds the programs of the two referees of version k and their outputs. Its `README.md` says which result each of them tests. Two of them are independent searches which do not use the rules of the paper for giving up a case: `programs/R15_enum` (values of κ for r ≤ 9 and the size bound of Theorem 9.15) and `programs/second/R19_rules` (the rules of the supplement for r ≤ 8).

## Programs that need more than this folder

- `programs/R15_compare_sets.py`, `programs/second/R19_manchon.py` and `programs/second/R19_tables.py` contain paths of the folder of the whole project. For the first two, put this folder at `release/papers/C-end-coefficients/` in some folder and run them from that folder; the first also expects the files `R15_enum_*.txt` in `check-outputs/paper-C-referee-2026-12-27/` there. The third needs the two csv files of the Python package `database_knotinfo` in `knot-tables/download/knotinfo/database_knotinfo/csv_data/`; they are not included.
- `code/link-table/extract_links.py` needs the same two csv files. Its result `links.txt` is not included either.
- `programs/second/R19_census.py` and `code/knot-tables/census_statistics.rs` read files with the Jones polynomials of the prime knots of Burton's census, which are not included. `code/knot-tables/ends_table.py` reads the output of the second one. So the counts for the knots with up to 19 crossings in Section 10 and Table 5 cannot be repeated from this folder alone. The program `sig-jones`, which computes such files from the public census, is in the folders of Papers A and B.
- `programs/second/R21_small.py` needs Regina, and expects it in the folder `/pylib` and the folder `programs/second` at `/second`, as in a Docker container.
- `code/knot-tables/first-set/` and `second-set/` need Regina and the public tables of knots.
- `code/kappa-extend/Q2_fixed_runs.sh` reads `Q2_rank9_from20.txt`, which is not included, and it and `Q2_fix_test.sh` read the complete list for rank 7 as `Q2_out/lists/L7all.txt.gz`, which is not included either. `LARGE-FILES.md` and `code/README.md` give the commands that make the two lists.
- `code/homology-ranks-9-10/checks/compare.py` reads the outputs for single graphs of ranks 7 and 8, which are not included; the programs in `code/homology/` make them again.
- `code/golden-ratio/D16_run.sh` names further programs `D16_opt_run.sh`, `D16_opt.py` and `D16_opt2.py`, which are not included. They were used for a search for better weights that the paper does not use.

## Result, program, command, output, time

The commands are written out in `code/README.md`. The times are processor times.

| Result | Program | Command (short form) | Output | Time |
|---|---|---|---|---|
| κ(r), r ≤ 6 | `code/kappa-first`, `kappa-second` | `t3c_kappa 6 11 6`, `t3d_kappa 6 11 6` | `results/` in both folders | about 5 and 2 hours for r = 6 |
| κ(7) = 21 | `code/kappa-seven-A` | `kappa7 7 0 end 1 out.txt` | `results-corrected/` | 1.1 hours |
| | `code/kappa-seven-B` | `second 7 14 4 out.txt` | `N_second_rank7_graphs.txt` | 3.4 hours |
| κ(8), and κ(10) from m(9,16) | C, `code/kappa-list-C` | `Q_list 8 15 P 64`, `Q_list 9 17 P 64 16 16` | `Q_list_rank8*`, `Q_list_rank9*` | 0.6 and 2 hours |
| κ(8), κ(9) | D, `code/kappa-list-D` | `R_polygon 9 N P 24` | `R_polygon_*` | see the log |
| | E, `code/kappa-list-E` | `E_run8.sh`, `S_run9.sh` | `E_rank8*`, `S_gen_rank9*` | 3 minutes and 1.1 hours |
| κ(11), values m(10,s) | C with two more conditions | `Q2_list_filter 10 19 P 512 N N` | `code/kappa-list-C/Q2_rank10*` | 40 hours |
| | E | `W_gen fast 10 N 50 P PARTS` | `code/kappa-list-E/W*_rank10*` | 9 hours, and 25 hours for classes 19, 19 |
| κ(12) = 233 | F, `code/kappa-extend` | `W_extend g1 11 20 20 117 55 72 …` | `W_ext/`, `W_critical.txt` | 15 seconds |
| | G, `code/kappa-extend` | `Q2_extend 11 20 20 117 …` | `G_runs.txt` | 15 minutes |
| κ(13) = 377 | F, `code/kappa-extend` | `W_extend` for rank 11 with a class of 19 and rank 12 with a class of 22 | `W_ext/`, `W_critical.txt` | under 2 minutes for each run |
| | G, `code/kappa-extend` | `Q2_fixed_runs.sh` | `G_runs.txt` | about 1 hour with all other runs |
| | W, `code/kappa-direct` | `W_queue.sh`, `W_collect.py`, `W_chain13.py` | `results/collect.txt`, `chain_all.txt` | 9.6 hours |
| κ(r) ≤ (1677/2104)·1.677^r | none; tests: `code/exponential-bound` | `D14_cases exh 7 0 1` | `results/D14_total.out` | minutes |
| homology, ρ ≤ 8 | `code/homology` | `D11_full 7 13 0 1` | `D11_full_ranks2to7_and_8.txt` | 45 seconds for ρ = 7 |
| homology, ρ = 9, and genus 10 | `code/homology-ranks-9-10` | `betti9 run 9 all P 10 OUT` | `rank9/merge.txt` | 0.9 hours |
| homology, genus 11 | the same | `betti9 run 10 18 P 10 OUT` | `rank10-size18/merge.txt` | 3.9 hours |
| homology, genus 12, and m(11,20) = 110 | `code/homology-rank-11` | `src/D22_run.sh OUT` | `results/compare.txt`, `logC.txt`, `logE.txt` | 12.7 hours with C, 4.2 with E |
| | the same | `homology --rank 11 --sizes 20 --mode largest --parts 4096` | `results/package-run/merge.txt` | 4.2 hours |
| exception in Remark A.4 | `code/golden-ratio` | `D19_verify.py D19_counterexample_rank8_rows.txt` | `results/verify_rank8.out` | under a minute |
| fans, Proposition A.5 | none; tests: `verify.py`, `code/golden-ratio` | `X_c_fans.py 5 11`, `D18_fan_check.py 12` | `results/X_c_fans.txt`, `D18_fan_check_12.out` | minutes |
| Theorem B with components | `verify.py`; tests: `programs/second/R19_tables.py`, `R19_random.py` | see `programs/README.md` | `verify-output.txt`, `programs/second/*.txt` | seconds in `verify.py` |
| tables of small knots and links | `code/knot-tables` | scripts in `first-set/`, `second-set/` | the text files next to them | not recorded |

`LARGE-FILES.md` lists what was left out. The licences are in `LICENCE.md`.
