# Knots whose Jones polynomial is 1 modulo m

## What the paper proves

The paper studies knots whose Jones polynomial V or HOMFLY-PT polynomial P is congruent to 1 modulo an integer m but is not 1.
By computer, the smallest prime knot of this kind for V and m = 5 has 17 crossings; among the prime knots with at most 19 crossings there are exactly four, and only m = 2, 3, 4, 5 occur.
The question whether such knots exist for every m is due to Eliahou and Fromentin.
The paper gives a closed 4-braid for P and m = 5, which gives an explicit answer to a question of Baader for 5; existence already followed from printed results.
It proves gluing rules under which moduli multiply. They give infinitely many prime knots of this kind with unknotting number one for every m = 2^a 3^b 5^c > 1, and explicit knots for 6, 10, 15 and other moduli.
If V is congruent to t^k modulo m, then 6m divides k.
It treats closed 3-braids, counts Jones polynomials modulo 3, and replaces one crossing at a time by rational tangles from 78 infinite families; for the hyperbolic knots with at most 19 crossings this gives no knot for V and m = 7.

## Compile

`./compile.sh` compiles `paper.tex` three times in the Docker image `texlive/texlive:latest-small`, without network. The result is `build/paper.pdf`. The file `paper-A-draft-2026-12-27h.pdf` is such a compiled copy.

## Verify

Install Regina's Python package (version 7.4) in the folder `pylib` (or give another folder with `--regina`), then run from this folder:

    docker run --rm --network none --cpus=2 --memory=4g -v "$PWD":/r:ro sagemath/sagemath:latest sage -python /r/verify.py

It takes 7 to 15 minutes on two cores; the time varies because Regina looks for some triangulations at random. The script skips a check when a file that it needs is not in this folder, and says so in one line. Expected last lines, as the folder is published:

    416 checks passed in the three old scripts, 296 in this one; 0 failures
    27 checks of the three old scripts and 26 of this one were SKIPPED for missing files

With the public tables of the next section put in place, but without the large files of `LARGE-FILES.md`:

    494 checks passed in the three old scripts, 416 in this one; 0 failures
    4 checks of the three old scripts and 6 of this one were SKIPPED for missing files

For version e the script was also run with all the files of `LARGE-FILES.md` put in place, and none of these ten checks was skipped or failed. This run was not repeated for version f.

Some comparisons with SageMath's own routine for the Jones polynomial are stopped after 120 seconds, and the script says so.
One knot never finishes in this time and is not counted in the numbers above. A second one takes close to the limit, so on a busy machine the first number can be one lower (415 instead of 416, or 493 instead of 494).
The saved output is `outputs/verify-output.txt`; it was made without the public tables.

The checks that are skipped even with the public tables are:

- three checks that each braid of Gibson, Williamson and Yacobi has Burau matrix 1 modulo 5, and one check that the recorded 347-crossing braid is built from the first of them;
- the lengths of the starting lists of test (b) with at most 17 crossings, and that the numbers of knots of those runs add up;
- four checks that the runs of test (b) on the knots with 18 crossings left no knot out.

## Public tables that are not included

Two tables made by other people are not in this folder, because we found no written terms that allow us to pass them on. Our programs made extracts of them, and `verify.py` reads some extracts of the first table.

**1. The census of prime knots with at most 19 crossings, by Benjamin A. Burton.**

- How it is cited: B. A. Burton, *The next 350 million knots*, 36th International Symposium on Computational Geometry (SoCG 2020), LIPIcs vol. 164, pp. 25:1–25:17.
- Where to download it: https://people.smp.uq.edu.au/BenjaminBurton/knots/ (11 GB; the eleven files are named in `code/census-check/census.sha256`).
- What was taken from it: the names and signatures of the knots that a program found. The extracts are listed below.
- Where to put them: at the paths listed below, under `outputs/`.
- Which checks then run: the check that the printed tables of knots agree with the results of the searches, the counts of Table 2 from the stored results, the numbers taken from the lists of recorded knots, and the checks of the tangles of test (b).

| extracts under `outputs/` | how to make them again |
|---|---|
| `knot-tables/moduli/rust_17n-hyp.csv`, `rust_18n-hyp.csv`, `rust_19n-hyp.csv`, `rust_upto16.csv`, `pat_upto16.csv` | `bzcat TABLE.csv.bz2 \| jones-scan WORKERS > RECORDS.csv` |
| `knot-tables/moduli/upto16.csv`, `python_partial_17_18.csv`, `knot-tables/scan_mod5_17to19.log` | `knot-tables/scan_all_moduli.py` and `scan_parallel.py` |
| `knot-tables/homfly/recorded.csv` | `knot-tables/homfly_recorded.py` |
| `knot-tables/twist/*.csv`, `knot-tables/twist/all-lengths/*.csv`, `knot-tables/tangle-all/*.csv`, `check-outputs/all_*`, `found/small-knots/*.txt` | the programs of tests (a), (b) and (c) in the table of results below; these are long searches |
| `check-outputs/settle-2026-12-24/E_pd_*`, `J_pd_*`, `J_index_map.txt`, `J_jones_upto13.txt`, `L_seeds.json` | lists of crossings that Regina makes from the signatures in the census |
| `version-f/codes.json` | `sage -python code/version-f/read_codes.py REGINA_FOLDER` |

**2. The Jones Polynomial Database, by Ryan Maguire (Dartmouth College).**

- How it is cited: R. Maguire, *Jones Polynomial Database*, and the thesis that it accompanies; both are in the references of the paper.
- Where to download it: https://knots.dartmouth.edu/jones_polynomial/.
- What was taken from it: the knots with greatest common divisor at least 2.
- Where to put them: `outputs/knot-tables/dartmouth-jones/hits2/12n_hyp.csv` to `19n_hyp.csv`. Each is made with `xz -dc FILE | tar -xO | table-gcd`. The file `outputs/check-outputs/settle-2026-12-25/Y_homfly_census.txt` is the output of `Y_homfly_census.py`.
- Which checks then run: none, because `verify.py` does not read these files. They only repeat the comparison of our counts with those from this database, which Section 17 of the paper describes. The counts themselves are in the `.log` files of the same folder.

Without these extracts `verify.py` takes the names and the signatures of the knots from the tables that the paper prints, and it still computes the Jones polynomials of these knots.

## Repeat the census check

One command reads the whole census of prime knots with at most 19 crossings and compares the result with Tables 1 and 2 of the paper:

    code/census-check/run.sh CENSUS_FOLDER WORK_FOLDER

`CENSUS_FOLDER` holds the eleven files of Burton's census, 11 GB, named in `code/census-check/census.sha256` (https://people.smp.uq.edu.au/BenjaminBurton/knots/).
The command first compares their SHA-256 checksums with those of the files that we used, which were downloaded on 22 and 23 December 2026.
It needs Rust, Python 3, `bzip2` and `tar`, and about 24 minutes with 14 threads on a laptop (49 minutes with 12 threads in the run of the referee who wrote the program).
The last line is `THE CENSUS CHECK AGREES WITH THE PAPER`; a run is saved in `outputs/version-f/census-check.txt`.

This program was written by the first referee of version e (an AI agent) without use of our programs. It is independent of `knot-tables/jones-scan`, which made the stored results.

## How the folder is laid out

- `code/` holds the programs, and `outputs/` holds the data that `verify.py` reads and the saved outputs of the programs.
- Both use the file paths of the original collection of files, which are the paths that the paper names. `verify.py` joins them into one temporary folder.
- To run a program, make that joined folder yourself: `mkdir tree && cp -r code/. tree && cp -r outputs/. tree`. Then run the commands below from `tree/knot-tables`.
- The Python programs for the SageMath image expect `tree/knot-tables` to be mounted at `/work` (`-v "$PWD":/work`), with Regina in `/work/pylib`.
- The Rust programs need no outside packages: `cargo build --release` in `jones-scan` or `burau-search`.
- `code/paper-1`, `code/paper-2` and `code/paper-3` hold the three earlier check scripts (and two of the earlier drafts, which they read). `verify.py` runs them unchanged except for their paths and the skipping of missing files. The drafts are superseded by `paper.tex` and are here only as input of these checks. From `code/paper-1/paper.tex` the scripts compare the generated tables and some numbers of searches, and from `code/paper-2/paper.tex` the generated tables; no PDF of either draft is included.
- `code/version-f` and `outputs/version-f` hold the programs and data that are new in version f. They run from this folder and do not need the joined folder.
- `programs/second/` holds a program of the second reader of version f, with its output. `verify.py` reads the output.
- `outputs/results-draft.md` is a short extract with the eight table rows that one of those scripts looks for.
- In the logs, the names of the machines are replaced by HOST1, HOST2 and so on.

## Results, programs and outputs

Paths of programs are under `code/`, paths of outputs under `outputs/`.

| result | program | command | output |
|---|---|---|---|
| Every explicit knot and braid in the paper, and the tables in its generated blocks | `verify.py`, `paper-1/2/3/verify.py` | see above | `verify-output.txt` |
| Census: Jones polynomials of all knots up to 19 crossings | `knot-tables/jones-scan` (main program) | `bzcat TABLE.csv.bz2 \| jones-scan WORKERS > RECORDS.csv` | `knot-tables/moduli/rust_*` |
| Whole census again, by the independent program | `census-check/` | `code/census-check/run.sh CENSUS_FOLDER WORK_FOLDER` | `version-f/census-check.txt` |
| Regina as a second program, up to 17 crossings and for m = 5 | `knot-tables/scan_all_moduli.py`, `scan_parallel.py` (Regina) | `sage -python /work/scan_parallel.py 5 WORKERS TABLE.csv.bz2` | `knot-tables/scan_mod5_*.log`, `knot-tables/moduli/upto16.csv`, `python_partial_17_18.csv` (not included) |
| Comparison with the Dartmouth tables | `knot-tables/jones-scan/src/bin/table-gcd.rs` | see the head of the program | `knot-tables/dartmouth-jones/hits2/` |
| Closed 3-braids up to 14 letters | `check-outputs/settle-2026-12-24/E_three_braids.cpp`, `J_three_braids.cpp` | `g++ -O2`, then run | `E_three_braids.txt`, `J_three_braids.txt` |
| Closed 3-braids with full twists | `jones-scan`, `three-braids` | `three-braids all 14 10 THREADS` | `knot-tables/braids3/all.log` (the table is listed in `LARGE-FILES.md`) |
| Periodic knots | `check-outputs/settle-2026-12-24/E_periodic.py`, `J_periodic.py` | `sage -python FILE.py` | `E_periodic.txt`, `J_periodic.txt` |
| Counts modulo 2 and 3 | `knot-tables/census/jones_modulo_p_windows.py` | `python3 -I -u census/jones_modulo_p_windows.py PRIME WIDTH [joins] [families]` | `check-outputs/jones_modulo_2_*`, `jones_modulo_3_*` |
| Test (a), rows of crossings | `jones-scan`, `row-all-lengths`; `knot-tables/twist/all-lengths/` | see the heads of the programs | `check-outputs/all_lengths_hits_by_complement_2026-12-25.json` |
| Test (b), rational tangles | `jones-scan`, `tangle-all`; `knot-tables/tangle-all/` | `bash tangle-all/run_census.sh NAME FAMILIES WORKERS SECONDS LISTS...` | `check-outputs/all_tangles_raw_*`, `found/tangles-2026-12-24/` |
| Rule of test (b) against direct computation | `check-outputs/settle-2026-12-24/E_tangles.py` | `sage -python E_tangles.py` | `E_tangles.txt` |
| Test (c), several crossings | `jones-scan`, `twist-search` | `twist-search WORKERS PLACES MAXIMUM_ROW MINIMUM_G < seeds.csv > records.csv` | `knot-tables/twist/A_triples_17to19.*`, `B_quads_17to19.*`, `C_quads3_upto16.*` |
| Test (d), Montesinos knots | `jones-scan`, `montesinos-scan`; `knot-tables/montesinos/` | `montesinos/run_queue.sh` and the `run_terms_*.sh` | `knot-tables/montesinos/run.log`, `out/` |
| Test (e), plats and braids | `jones-scan` `plat-*` and `burau-order`; `burau-search` | see the heads of the programs | `knot-tables/plats/out/`, `knot-tables/burau/run.log` |
| Counts of HOMFLY m-trivial knots | `knot-tables/homfly_recorded.py`; recount `check-outputs/settle-2026-12-25/Y_homfly_census.py` | `sage -python` | `knot-tables/homfly/recorded.csv`, `Y_homfly_census_summary.txt` |
| Codes of the knots and pieces printed in the paper | `version-f/read_codes.py` | `sage -python code/version-f/read_codes.py REGINA_FOLDER` | `version-f/codes.json` |
| Glued knots of Table 10 and the knots G_n of Theorem C | `version-f/glued_knots.py`, `diagrams.py` | `python3 code/version-f/glued_knots.py` | `version-f/glued.json` |
| Table 10, column "simplified" | `version-f/simplify.py` | `sage -python code/version-f/simplify.py REGINA_FOLDER` | `version-f/simplified.json` |
| Connected sums of two different knots | `version-f/connected_sums.py` | `python3 code/version-f/connected_sums.py` | `version-f/connected_sums.txt` |
| Further checks of G_1 for m = 5 | `version-f/large_knot.py` | `sage -python code/version-f/large_knot.py REGINA_FOLDER` | `version-f/large_knot.txt` |
| Crossing changes and Alexander polynomials of the knots G_n of Theorem C | `family5.py` in `programs/second/` | `sage -python programs/second/family5.py 2,3,4,5 REGINA_FOLDER` | `family5_output.txt` in `programs/second/` |
| Starting set of Section 7.3 | `version-f/collect_modulo_3.py` | see the head of the program | `version-f/polynomials_modulo_3.txt` |
| Figure 1 | `version-f/draw_figure.py` | `sage -python code/version-f/draw_figure.py` | `version-f/figure-1.tex` |

The commands for `version-f` run in this folder. `verify.py` uses `code/version-f/checks.py` to check these results.

The exact command lines of several of the long searches were not recorded; the table gives the form of the command.

## Machine-checked proofs (Lean)

`code/lean-library/our-work/` holds our own Lean files: statements, proofs and certificates.
They need Lean 4 (`leanprover/lean4:v4.33.1`) and the library "Quantum topology in Lean", https://github.com/formal-math-library/quantum-topology, at commit `4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf`, which is not copied.
`code/lean-library/README.md` says how to build the proofs with the script `build.sh` in the same folder, and how much time and memory each file needs.
Four of the ten files in `our-work/OurCheck` were built again from this folder on 29 December 2026: `Divisibility`, `SinglePower`, `Consequences` and `ResidueClasses`. The other six, which hold the certificates of single knots and the statements on prime powers, were not built again here. They were built on 24 December 2026 in the original project; the Lean files here differ from the original ones only by a comment in the first line.

## What is not included, and why

- Files above 20 MB, including the lists of knots: see `LARGE-FILES.md`.
- The raw output files of test (a) (about 320 MB in many files). The classified hits that `verify.py` reads contain extracts of the census and are not included either.
- Extracts of public tables, and the tables themselves: see "Public tables that are not included" above.
- Other third-party material: the braids file of Gibson, Williamson and Yacobi, Regina, SageMath and the Lean library.
- The programs that searched for the pieces of the glued knots and for the braid data in `outputs/data/`. These searches are not part of any proof; `verify.py` checks their results.
- Logs that only recorded the load of the machines.

## Programs that need more than this folder

The folders `census`, `tangle-all`, `twist` and `jones-scan` below are in `code/knot-tables`, and `settle-*` in `code/check-outputs`. Saved outputs that contain extracts of public tables are not included.

- **Large lists of knots.** `verify.py` skips ten checks without them. The programs `representatives_*.py` and `jones_modulo_*_windows.py` in `census/`, and `describe_hits.py`, `check_hits.py`, `unknot_check.py`, `twin_check.py`, `run_upto16.sh`, `run_19_on_laptop.sh`, `run_19_streams.sh` and `run_share_on_laptop.sh` in `twist/all-lengths/`, also read such lists. `LARGE-FILES.md` says how to make the lists of knots and their Jones polynomials. The files `census/reduced_18n_*` and `census/reduced_19n_*`, which `jones_modulo_p_windows.py` and `version-f/collect_modulo_3.py` read are made by the program `census/reduce_polynomials.py` from the lists of Jones polynomials.
- **Collected lists of test (a).** `classify_all.sh`, `classify_hits.py`, `classify_hits_by_complement.py`, `unconfirmed_lines.py`, `count_distinct_knots_for_5.py`, `describe_hits.py`, `check_hits.py` and `twin_check.py` in `twist/all-lengths/`, and `regina_classify.py` and `check_against_reference.sh` in `tangle-all/`, need `all_hits_current.csv` or `hit_seeds.csv`. These two files were collected from the raw output of test (a), which is not included.
- **Helper modules.** The eight helper programs `E_bracket.py`, `J_common.py`, `U_common.py`, `U_4_mutants.py` (in `settle-2026-12-24/`), `chain_glue.py`, `nearby_adjacent.sh`, `diagrams_nearby.py` and `census/reduce_polynomials.py` were added on 29 December 2026. Here they were only tested in part: `E_bracket.py` and `J_common.py` load, and the others were not run again. The two `U_` programs also need SnapPy, and `J_common.py` reads lists of crossings that are extracts of the census.
- **Earlier states of two lists.** `tangle-all/update_registry.py` and `tangle-all/apply_smaller_drawings.py` changed the lists of knots once, and read the lists as they were before. These earlier lists, and some outputs that the two programs read, are not included.
- **`settle-2026-12-25/Y_homfly_census.py`** needs `Y_candidates.txt`, a list of knots taken from the Dartmouth tables. `L_census_table.sh`, `table-gcd` and the comparison with the Dartmouth tables need these tables. Neither is included.
- **`tangle-all/check_against_reference.sh` and `J_tangles.py`** read `tangle-all/families_4.txt`, which `python3 knot-tables/tangle-all/families.py 4` writes.
- **`code/paper-2/verify.py`** checks the braids of Gibson, Williamson and Yacobi only if their file `MagmaCheck.m` is present; see `LARGE-FILES.md`.
- **Other software.** Many programs need SageMath and Regina, and `tangle-all/find_mutations.py` and `tangle-all/apply_smaller_drawings.py` need SnapPy. The Lean proofs need the library "Quantum topology in Lean".

## Checks made by referees

All referees so far are AI agents. **No mathematician has read the proofs.**

- An earlier referee read an earlier version, derived the proofs again by hand and recomputed many of the numbers with separate programs.
- Two referees worked on version e on 27 December 2026. The first found no error in a theorem of the paper, repeated the census check, and listed corrections. The second checked this list with separate programs and corrected some of its points.
- Version f applies these corrections. A second reader, R22, read it as printed, and found no false statement, no wrong number and no gap in a new proof. This reader also ran `verify.py` and the census check.
- Version g makes the small repairs that this reader proposed. These sentences have been read only by the agent who wrote them. Version h adds one reference and two sentences on it after the proof of the bound 106.
