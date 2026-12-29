# The Jones polynomials of knots modulo 2

## What the paper proves

Aiello, Baader and Ferretti showed that the Jones polynomial of a knot, reduced modulo 2, lies in one of eight residue classes modulo (1+t)^4 (1+t+t^2)^2.
The paper proves that every Laurent polynomial over the field with two elements in these classes is the reduction of the Jones polynomial of a knot.
Hence, for b - a >= 7, exactly 2^(b-a-4) Laurent polynomials modulo 2 with exponents in [a, b] are Jones polynomials of knots, which answers Question 2 of these authors completely. Their Questions 1 and 3 stay open.
The knots are twist knots into which a tangle is inserted, and mirror images of such knots.
The tangle is made from an explicit pure braid with four strands and 52 crossings and its conjugates by powers of the first generator.
Version f adds a description of the allowed polynomials without a table (Proposition 1.3), infinitely many knots for each of them (Corollary 3.7), and the exact number of classes for odd primes (Proposition 5.4).
The theorem has also been proved in Lean 4, for knots given by planar diagram codes. Section 6 of the paper says what the formal proof covers, and `lean/README.md` says how to rebuild it.

## Compile

`./compile.sh` compiles `paper.tex` three times in the Docker image `texlive/texlive:latest-small`, without network. The result is `build/paper.pdf`. The file `paper-B-draft-2026-12-27g.pdf` is such a compiled copy.

## Verify

    python3 -I verify.py

Python 3 and its standard library are enough. The expected last line is `checks passed: 88, failed: 0`, after about 20 seconds.

To compare with Regina as well, install Regina's Python package (version 7.4) in a folder, for example `pylib`, and run `python3 verify.py --regina pylib`.
The saved run `outputs/verify-output.txt` was made this way in the SageMath Docker image, and Regina agreed on 170 diagrams.

`verify.py --write` rewrites the generated parts of `paper.tex`.

## Results, programs and outputs

The programs in `code/original` and `code/prime-17` are run from their own folder.

| result | program | command | output |
|---|---|---|---|
| Lemmas 3.2 to 3.6, the writhe lemma, the tables, Theorem 1.1 and Proposition 5.3 in finitely many cases | `verify.py` with `code/*.py` | `python3 -I verify.py` | `outputs/verify-output.txt` |
| Propositions 1.3 and 5.4, Corollary 3.7, the text after Proposition 5.1 and the remark in Section 5.1, in finitely many cases | `verify.py`, part 8, with `code/additions.py` | `python3 -I verify.py` | `outputs/verify-output.txt` |
| The same statements, tested by the two referees with their own programs | `programs/R16_tests.py`, `programs/R17_*.py`; `programs/README.md` says which result each one tests | `python3 programs/NAME.py` | `programs/*.out` |
| Second check of Lemmas 3.3 to 3.5 | `code/original/D10_algebra.py` | `sage -python D10_algebra.py` | `outputs/D10_algebra.out` |
| Test of 112 knots (Section 4) | `code/original/D10_knots.py` | `sage -python D10_knots.py PYLIB` | `outputs/D10_knots.out` |
| Extra checks related to Proposition 5.1 | `code/original/D10_general_p.py` | `sage -python D10_general_p.py PYLIB` | `outputs/D10_general_p.out` |
| First research version of the checks | `code/original/D8_proof_check.py` | `python3 -I D8_proof_check.py NUMBER` | printed |
| The search that found the braid u (not part of the proof) | `code/original/D8_search_unipotent.py`, `D8_unipotents.py` | `python3 -I D8_unipotents.py DEPTH` | printed |
| The remark in Section 5.1: the check of the kernel braids | `code/prime-17/G2_check.py` | `python3 -I G2_check.py` | `outputs/prime-17/G2_check.out` |
| The remark in Section 5.1: the search modulo 17 | `code/prime-17/G1_search.rs` | see `code/prime-17/README.md` | `outputs/prime-17/G1_search_*.out` |
| Remark 6.1(4): test of the formula over the integers for 30 diagrams | `code/integral_bracket.py` | `python3 -I code/integral_bracket.py` | `outputs/integral_bracket.out` |
| Section 6: the formal proofs | `lean/src/PaperB` | see `lean/README.md` | `lean/logs/clean.log` |
| Alternating knots with 15 to 19 crossings (Section 5.2) | `code/census/D8_census.rs` | see below | `outputs/D8_census_mod2.out` |

`PYLIB` is the folder that holds Regina's Python package.

## The count over the alternating knots (Section 5.2)

This count needs about 5 GB of input files that are not included; `LARGE-FILES.md` says how to make them. With the input files in one folder:

    rustc -O code/census/D8_census.rs -o D8_census
    cat jones_upto16.csv jones_17a.csv jones_18a.csv jones_19a.csv | ./D8_census 2 > D8_census_mod2.out

The count itself takes about one minute on one core. The copy in this folder was run on the original input files and gave the saved output exactly.

## What is not included

- The census of knots (B. Burton, https://people.smp.uq.edu.au/BenjaminBurton/knots/) is third-party data and is cited, not copied.
- The files computed from it are too large; see `LARGE-FILES.md`.
- Regina and SageMath are third-party software.
- `verify.py` needs no large file and skips no check.

## Programs that need more than this folder

- `code/prime-17/G1_run.sh`, and `G1_run_all.sh`, which starts it, call a helper `run-capped.sh` that limits memory and time and is not included. The search runs without these scripts: `code/prime-17/README.md` gives the command, and `G1_run_all.sh` lists the arguments of all runs.
- `code/census/D8_census.rs` reads about 5 GB of Jones polynomials that are not included. `LARGE-FILES.md` says how to make them from the public census of knots with the program in `code/census/jones-scan`.
- `code/original/D10_knots.py` and `D10_general_p.py`, and `verify.py` with the option `--regina`, need Regina. The three programs `D10_*.py` are run with SageMath. The last part of `programs/R17_4_count.py` needs numpy.
- The Lean proofs need the libraries that `lean/README.md` names.

## Checks made by referees

All referees are AI agents. No mathematician has read any proof, and no person has compared the Lean statements with the paper.

- **25 December 2026:** a referee read the whole text, redid every calculation by hand, recomputed the single machine step twice with separate code, and drew 82 knots with a program of their own, whose Jones polynomials agreed with the targets. The referee accepted the paper after a list of corrections, which are in the text.
- **26 and 27 December 2026:** two agents checked the remark in Section 5.1 of versions d and e. Its last part has a new proof in version f. Another agent rebuilt the Lean proof and compared the formal statements with the paper; every statement in Table 3 proves what the paper says.
- **27 December 2026:** a further referee read version e, found no error and no gap in the proof of Theorem 1.1, recomputed the tables with new programs, and proposed the additions of version f with proofs. A second, hostile referee checked these proofs line by line and with separate programs, and found no counterexample.
- **The text of version f** was then checked as printed by a second reader (R18). Every theorem, proposition, corollary and proof was found correct. One sentence after Proposition 5.1 was false and is corrected in version g. The few sentences that version g changes have been read only by the agent who wrote them.
