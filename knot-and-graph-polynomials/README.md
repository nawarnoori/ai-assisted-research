# Seven preprints on the Jones polynomial and the Tutte polynomial: sources, programs and results

This folder belongs to seven papers by Nawar Noori. The papers are archived on Zenodo, where they were published on 29 December 2026; the table below gives their DOIs. Here are the PDFs, their LaTeX sources, the programs, the computed results, the proofs that were checked by the proof assistant Lean, and some general programs. The address of this folder is https://github.com/nawarnoori/ai-assisted-research/tree/main/knot-and-graph-polynomials.

## Status of these papers

The results, proofs, programs and texts were produced by AI models (Claude, by Anthropic), directed by the author, who chose the problems. The author is not able to check the proofs, and no human mathematician has read them yet. The computed results can be rerun with the programs in this folder, with the exceptions that the README files list. Some statements were checked by the proof assistant Lean; the first page of each paper says which. All other proofs were checked only by further AI agents and should be treated as unrefereed. Corrections are welcome.

## The papers

| | folder | title | DOI on Zenodo |
|---|---|---|---|
| A | [A-jones-one-modulo-m](papers/A-jones-one-modulo-m) | Knots whose Jones or HOMFLY-PT polynomial is trivial modulo an integer | [10.5281/zenodo.25760550](https://doi.org/10.5281/zenodo.25760550) |
| B | [B-jones-modulo-2](papers/B-jones-modulo-2) | The Jones polynomials of knots modulo 2 | [10.5281/zenodo.25760496](https://doi.org/10.5281/zenodo.25760496) |
| C | [C-end-coefficients](papers/C-end-coefficients) | Extreme coefficients of the Jones polynomial of links whose crossing number is close to the span | [10.5281/zenodo.25760559](https://doi.org/10.5281/zenodo.25760559) |
| F | [F-jones-and-colourings](papers/F-jones-and-colourings) | The Jones polynomial near t = −1, the double branched cover and Fox colourings | [10.5281/zenodo.25760581](https://doi.org/10.5281/zenodo.25760581) |
| G | [G-leading-coefficient](papers/G-leading-coefficient) | The first coefficient of the Jones polynomial at t = −1 and the Bianchi–Massey tensor of the double branched cover | [10.5281/zenodo.25760583](https://doi.org/10.5281/zenodo.25760583) |
| H | [H-slice-links](papers/H-slice-links) | The Jones polynomial of slice links | [10.5281/zenodo.25760629](https://doi.org/10.5281/zenodo.25760629) |
| I | [I-tutte-sandpile](papers/I-tutte-sandpile) | The Tutte polynomial and the invariant factors of the sandpile group | [10.5281/zenodo.25760631](https://doi.org/10.5281/zenodo.25760631) |

The letters D and E belonged to two earlier drafts that Paper F replaces. They are not in this folder.

## How to run a check

Each paper has a script `verify.py`, which repeats its computations or tests the stored results. Go to the folder of a paper and run the command of this table. The `README.md` there names the program, the command and the saved output for every result.

| paper | command | needs |
|---|---|---|
| A | `docker run --rm --network none --cpus=2 --memory=4g -v "$PWD":/r:ro sagemath/sagemath:latest sage -python /r/verify.py` | Docker, SageMath, and the Python package of Regina 7.4 in the folder `pylib` |
| B | `python3 -I verify.py` | Python 3 |
| C | `python3 verify.py` | Python 3.12 or later, g++, the Boost header files |
| F | `python3 verify.py` | Python 3 with numpy; the Rust compiler for two of the checks |
| G | `python3 verify.py` | Python 3, g++ |
| H | `python3 verify.py` | Python 3, g++ |
| I | `python3 verify.py` | Python 3; the Rust compiler for the larger tests |

The checks take between half a minute and a quarter of an hour. `compile.sh` in each folder makes the PDF from the source; it needs Docker.

## Public tables made by other people

This folder does not contain them. Without them some checks of Papers A and C are skipped, and the scripts say which.

- The census of prime knots with at most 19 crossings, by B. A. Burton: https://people.smp.uq.edu.au/BenjaminBurton/knots/ (Papers A, B, C and F).
- The Jones Polynomial Database, by R. Maguire: https://knots.dartmouth.edu/jones_polynomial/ (Papers A and F).
- LinkInfo and KnotInfo, through the Python package `database_knotinfo`: https://github.com/soehms/database_knotinfo (Paper C).

The section "Public tables that are not included" in the `README.md` of [Paper A](papers/A-jones-one-modulo-m/README.md) and of [Paper C](papers/C-end-coefficients/README.md) says how each table is cited, where its extracts must be put and which checks then run.

## Files that are too large

No file was left out of this folder because of its size.

Files that were never part of this collection because of their size are listed in the file `LARGE-FILES.md` of Papers [A](papers/A-jones-one-modulo-m/LARGE-FILES.md), [B](papers/B-jones-modulo-2/LARGE-FILES.md) and [C](papers/C-end-coefficients/LARGE-FILES.md), with the commands that make them again.

## General programs

The folder `tools/` holds faster or more general versions of programs used in the papers. The numbers in the papers were produced by each paper's own programs, with one exception: the table of the search in Remark 21.4 of Paper F was made with the program `braid-search` of `jones-mod-p` (for 20 and 24 letters with a faster copy of that program, which lies in the folder of Paper F). `jones-mod-p` computes Jones polynomials, `circle-graphs` lists the graphs of Paper C, and `distributed-run` holds scripts for a long job on several machines. The folder `data/` only says where each paper keeps its data.

## Licence

The texts, figures and computed data are under the Creative Commons Attribution 4.0 licence, and the programs under the MIT licence. See [LICENCE.md](LICENCE.md).
