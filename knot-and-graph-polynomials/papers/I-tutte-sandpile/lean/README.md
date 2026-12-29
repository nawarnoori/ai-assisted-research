# Lean source for Section 16 of the paper

Section 16 says exactly what is proved and what is not. There are two parts.

- **Part (A), `src/TutteSandpile`:** Theorems 1 and 2 of the paper and the numbers for the graphs K_5 and Y.
- **Part (B), `src/Weighted`** (with `src/JonesFitting`): Theorem 10.3, that is, Proposition 7.1 for the graphs of closed braids with unit weights. This is the main step of the second route in Section 10.3. The proof of Theorem 4 in Sections 7 to 9 is not formalised.

Lean 4.36.0 (`leanprover/lean4:v4.36.0`) is needed, with

- Mathlib, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- TauCeti (https://github.com/TauCetiProject/TauCeti), commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, and the packages it depends on.

## Build

`build.py` runs inside a container in which `/proj` is this folder and `/pkgs` is the folder with the packages, where Mathlib is already compiled. `build.sh` starts this container without network and with a memory limit:

    LEAN_PACKAGES=<folder with the packages> bash build.sh mylog 4 600s TutteSandpile.Check
    LEAN_PACKAGES=<folder with the packages> bash build.sh mylog2 8 600s Weighted.CheckWeighted

The arguments are the name of the log, the memory in GB, a time limit and the module. `LEAN_IMAGE` names the container image, which must contain Lean and Python 3.

- `logs/clean.log` is the log of the first build of part (A) from an empty folder. It ends with `ALL OK 32 of 32` and lists the axioms of the 26 statements in Table 4 of the paper.
- `logs/clean-weighted.log` is the log of the build of part (B) from an empty folder. It ends with `ALL OK 59 of 59` and lists the axioms of 23 statements.

The axioms are only `propext`, `Classical.choice` and `Quot.sound`. Both logs were made with other start scripts; `build.py` is unchanged. The copy of part (A) in this folder was built once more with the script above, and the statements and axioms were the same. **The copy of part (B) was not built again in this folder.** Its files are identical to those of the project in which the log was made.

`src/TutteSandpile` differs from the original project by one comment: line 7 of `Examples.lean` names the theorem `countConn_eq`; the original has `card_eq_countConn`, which does not exist.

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
export LEAN_PACKAGES=/path/to/arxiv/2310.02403/.lake/packages
bash build.sh mylog 4 600s TutteSandpile.Check
bash build.sh mylog2 8 600s Weighted.CheckWeighted
```

The arguments are explained above: the first build may use 4 GB and the second 8 GB, each for at most 600 seconds. On a slower computer give a longer time.

**4. Read the result.** Each log in `logs/` ends with a line `ALL OK` and `exit=0`: `ALL OK 32 of 32` for `mylog.log`, with the axioms of 26 statements, and `ALL OK 59 of 59` for `mylog2.log`, with the axioms of 23 statements. The script prints nothing itself. No line may contain the word `sorry`, and the lists may contain only the three axioms named below. This is what our logs `clean.log` and `clean-weighted.log` contain. The word `sorry` marks a proof that was left out in Lean, so there must be none. The three axioms `propext`, `Classical.choice` and `Quot.sound` are the standard axioms of Lean, on which Mathlib rests; a proof that was left out would appear in the lists as the axiom `sorryAx`. Warnings in the log about style or old names do not matter.

## Files of part (A)

| File | Content |
|---|---|
| Defs | graphs, N[c,m], the Laplacian, the group K |
| Linear, Minor | the matrix-tree theorem for principal minors (`det_redLap`) |
| Forests | Lemma 3.1 and Theorem 1 |
| Group | invariant factors, sets of roots, comparison with the definitions of Mathlib |
| Complete | the group of K_n and Theorem 2 |
| Examples | K_5 and Y |
| Check | prints all statements and their axioms |

The comments use the numbers of an older source document: "Theorem 3" is Theorem 1 of the paper, "Theorem 4" is Theorem 2, and "Theorem 1" is Theorem 4.

## Files of part (B)

| File | Content |
|---|---|
| Operators | the operators Theta_i (`hop`), their relations and the factorisation of 1 + w Theta_i |
| Curves, TraceFormula | closed curves and the trace of a product |
| Coefficients | the coefficients of the trace lie in ideals of minors |
| StateSum | the state sum of a weighted closed braid |
| Faces, Potential, CokerIso, Kernel | the graph of a closed braid; the matrix at x = 0 presents the cokernel of the Laplacian |
| Count, Main | the number of curves, the series F, the main theorem `coeff_Fsum_mem_fittingIdeal` |
| Gen, NormalForm, PathSum, Potts | auxiliary files |
| CheckWeighted | prints the axioms of the main statements |

The comments of part (B) use the numbers of version c of the paper: Lemmas 8.1 to 8.4, 9.2 and 9.3 and Proposition 7.1. Table 2 of the present version lists the same statements.
