# Lean source for Section 12 of the paper

`src/JonesFitting` contains formal proofs of Theorems A and B, up to sign, for closures of braid words. Section 12 says exactly what is proved. Lean 4.36.0 (`leanprover/lean4:v4.36.0`) is needed, with

- Mathlib, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- TauCeti (https://github.com/TauCetiProject/TauCeti), commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, and the packages it depends on.

## Build

`build.py` compiles the files. It runs inside a container in which `/proj` is this folder and `/pkgs` is the folder with the packages, where Mathlib is already compiled. `build.sh` starts this container without network and with a memory limit. The final statements are in `CheckLead.lean`.

## How to run this on another computer

You need Docker, about 40 GB of free disk space and a network connection for the first two steps. The build itself runs without network.

**1. Make the Docker image.** The proofs were built with Lean 4.36.0 (`leanprover/lean4:v4.36.0`). The `Dockerfile` in this folder makes an image with this version and Python 3; it has the same instructions as the one that made our image. Run in this folder:

```
docker build -t knot-lean:4.36.0 .
```

The image takes about 4 GB. On Linux, read the comment in the `Dockerfile` on the user number first.

**2. Get the packages.** We took them from the package for arXiv 2310.02403 in the public repository https://github.com/google-deepmind/formal-papers-2023, at commit `b88130070ffb844bc77a5c0ce553e87c8954dea7`. Its file `lake-manifest.json` fixes the commit of every package, among them

- Mathlib (https://github.com/leanprover-community/mathlib4), commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- TauCeti (https://github.com/TauCetiProject/TauCeti), commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.

These commands fetch the packages and the compiled files of Mathlib. Run them in a folder of your choice outside this one:

```
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-papers-2023.git
cd formal-papers-2023
git sparse-checkout set arxiv/2310.02403
git checkout b88130070ffb844bc77a5c0ce553e87c8954dea7
cd arxiv/2310.02403
docker run --rm -v "$PWD":/work -w /work knot-lean:4.36.0 lake exe cache get
```

The packages are then in the folder `.lake/packages` inside `arxiv/2310.02403`. They take about 15 GB. We fetched our packages with `lake exe cache get` in the same way, but we have not run these exact lines on a second computer.

**3. Run the build.** Run in this folder, with the complete path of the folder from step 2:

```
LEAN_PACKAGES=/path/to/arxiv/2310.02403/.lake/packages bash build.sh
```

The script limits the build to 6 GB of memory and to 580 seconds; both were enough for us. On 29 December 2026 it took about three minutes on sixteen cores of a laptop. On a slower computer set a longer time, for example `LEAN_TIME_LIMIT=1h`. The other settings are explained at the top of `build.sh`. The output goes to `logs/rebuild.log`, so our logs are not replaced.

**4. Read the result.** The script ends with the exit code 0 and prints `ALL OK 147 of 147`, 0 lines with the word `sorry`, 27 statements with a list of axioms, and the axioms `Classical.choice Quot.sound propext`. `logs/clean-theorems-A-B.log` is the log of our first build from an empty folder, and `logs/rebuild-2026-12-29.log` is the log of a build with the present `build.sh` in this folder. Both contain the same statements and the same axioms. The word `sorry` marks a proof that was left out in Lean, so there must be none. The three axioms `propext`, `Classical.choice` and `Quot.sound` are the standard axioms of Lean, on which Mathlib rests; a proof that was left out would appear in the lists as the axiom `sorryAx`. Warnings in the log about style or old names do not matter.

## The axioms

The log lists the axioms for 27 statements, among them all main ones. It does not list them for the helper statements `redMat_mulVec_eq_zero`, `mem_leftKer_iff` and `pairT_self`, which have a star in Table 1. They were compiled in the same build, and a separate check showed that they depend only on the three standard axioms. All lists contain only `propext`, `Classical.choice` and `Quot.sound`.

In versions g and h this folder also contained the files for Theorem D. They are now in the folder `lean` of paper H (`../../H-slice-links/lean`).

## Files

| Files | Content |
|---|---|
| Minors, Fock, CutTrace, Expansion, Braid, Coefficients, Main, Exists, Tests, Check | the Jones polynomial, the Burau matrix and the group H. These files are the same as in the folders `lean` of papers F and H. |
| Pairs, Split, TensorQ | pairs, the map Top, the tensor Q and its powers |
| Series, Compare | the Jones polynomial as a sum over choices of crossings |
| Even, Kernels, TheoremA, Forms, Common | Theorem A; the form with one common basis for nullity 2 |
| Contract, Border, Odd, OddSum, TheoremB | Theorem B |
| Examples, ExamplesB, CheckLead | examples; the final statements and the list of axioms |
| TestsB | numerical tests of Theorem B. This file is not part of the build. |

The formal statements were compared with this paper in a separate check by an AI system that had not taken part in the formalisation. No person has done this yet. The definitions to read first are `IsExpansion` (Main) and `homologyModel`. In the comments, `LEAN1` means the first ten files of the table.
