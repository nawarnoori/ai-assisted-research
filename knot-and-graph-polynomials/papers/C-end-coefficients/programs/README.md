# The programs of the two referees

These are copies of the programs with which two referees checked version k (R15, in this folder) and the additions to it (R19, in `second/`), with their outputs. The two programs `R21_*` in `second/` are from the check of version l. The referees wrote them without using the programs of the paper, except where the table says so. They are not part of `verify.py` and were not run again for versions l and m.

The commands of the referees were given in the folder of the whole project. `R15_compare_sets.py`, `R19_manchon.py`, `R19_tables.py` and `R19_census.py` contain or need paths of that folder: for the first, `release/papers/C-end-coefficients/` is the folder of this paper and `check-outputs/paper-C-referee-2026-12-27/` is this folder. `R19_tables.py` needs the two csv files of the Python package `database_knotinfo`, and `R19_census.py` needs tables of Jones polynomials which are not included. Rust programs are built with `cargo build --release --offline` in their folder.

## Two searches without the rules of the paper

| Program | What it does | Tests | Output |
|---|---|---|---|
| `R15_enum/` (Rust) | lists reduced bipartite circle graphs of rank r. For r ≤ 6 also without any rule for giving up; for r = 7, 8, 9 with a rule of its own. No upper limit for the larger class | κ(r) for r ≤ 9; m(9,16) = 42; the size bound of Theorem 9.15 (smaller class up to 2r+1 for r ≤ 7, up to 16 for r = 8, up to 17 for r = 9) | `R15_enum_r*.txt` |
| `second/R19_rules/` (Rust) | lists the sets X for every system Y, without rules and with each of the rules T1, T2, A (joins), A (size), B, C alone and with all | the rules of the supplement for r ≤ 8; as a control, rules made too strong by one | `second/R19_rules_*.txt` |

## The other programs

| Program | Tests |
|---|---|
| `R15_compare_sets.py` | the numbers of sets found by `R15_enum` against those of program W, r = 5 to 9 |
| `R15_hist/` | numbers of graphs for each value of \|f\| for r ≤ 7, against Section 9.5; `R15_programB_rank5_6.txt` is the output of program B for this comparison |
| `R15_bracket.py` | the bracket used by the other R15 programs |
| `R15_montesinos.py` | Proposition 7.1 and the bound of Theorem B with components on Montesinos links |
| `R15_extra.py` | Theorem B with components and Proposition 9.6 on random diagrams |
| `R15_zigzag.py` | Proposition 9.7, and both ends of D′ for g ≤ 5 |
| `R15_appendix.py` | Remark 9.17, Appendix A, and the numbers in the proof of Theorem 9.29 |
| `R15_package_verify.txt` | output of `verify.py` of version k in a copy of the folder, without tables of knots |
| `second/R19_lib.py`, `R19_selftest.py` | the tools of the second referee, and their test; Lemma 6.4 on 400 random diagrams |
| `second/R19_tables.py` | Theorem B on the links of LinkInfo up to 11 crossings, the knots of KnotInfo up to 13 crossings, and connected sums; the example 12n_814 |
| `second/R19_random.py` | Theorem B on random connected diagrams (two runs) |
| `second/R19_census.py` | Theorem B on stored polynomials of knots up to 17 crossings |
| `second/R19_montesinos.py`, `R19_extremal.py` | for which c and μ the bound is attained (Section 7); the hexagon diagram has 3 components (Section 6.2) |
| `second/R21_small.py` | all non-alternating prime reduced diagrams with 2 to 7 crossings, simplified with Regina: only (c, μ) = (6,3) and (7,2) remain (Section 7, "attained in no other case"). It needs Regina's Python module |
| `second/R21_nested.py` | that condition (6) in Section S1 of the supplement is needed |
| `second/R19_graph_lemma.py` | the inequality for graphs behind the first term in Theorem B |
| `second/R19_zigzag.py`, `R19_doubled_random.py` | Proposition 9.6 with both ends, for Γ_(g+1) with g ≤ 12 and for random pictures |
| `second/R19_manchon.py` | the exponents in Manchón's Theorem 9; it takes the diagram from `verify.py` |
| `second/R19_package_compare.py`, `R19_package_r*.txt` | the package behind genus 12 for the homology, run for ranks 2 to 8 and compared with `R19_rules` |
