# Lean source for Section 15.2 of the paper

`src/JonesFitting` contains formal proofs of the algebraic part of Theorem 1, for closures of braid words. The topological part of Theorem 1, and so the statements on slice links and on Milnor invariants, is not proved here, and nothing of the second half of the paper (Theorems 2 to 6) is. The table below lists what is proved. Lean 4.36.0 (`leanprover/lean4:v4.36.0`) is needed, with

- Mathlib, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- TauCeti (https://github.com/TauCetiProject/TauCeti), commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, and the packages it depends on.

These are the 39 files of the original project for this theorem, unchanged. In paper G, versions g and h, they were kept together with the files for Theorems A and B of that paper.

## What is proved

Let `w` be a braid word on n strands, and let mu be the number of components of its closure, defined as the number of cycles of the permutation of `w`. Let Pi be a group and g_1, ..., g_n elements of Pi, one for each strand. The letter sigma_i replaces the elements (a, b) at the places i, i+1 by (b, b^-1 a b), and its inverse replaces them by (a b a^-1, a). The hypotheses are:

- (H1) the word `w` maps the sequence g_1, ..., g_n to itself; these are the relations of the link group;
- (H2) there are mu chosen strands, one of them the first, such that every g_i is conjugate to the element of a chosen strand;
- (H3) the chosen elements satisfy the condition (M) of the paper.

In Lean, (H1) and (H2) form the structure `LinkData`, and (H3) is `CondM`. All names below belong to the name space `JonesFitting`. S(E) is the supersphere over a Grassmann algebra E.

| Statement | Names |
|---|---|
| (H1) to (H3) imply that the order at t = -1 is mu-1, with an odd leading coefficient | `order_eq_of_condM` |
| (H1) to (H3) imply that V is the Jones polynomial of the trivial link times W, with W(1) = 1 and W(-1) odd | `quotient_of_condM` |
| Lemma 5.2, with (H1) to (H3) in place of the link group | `exists_colouring`, `LinkData.exists_colouring` |
| the same conclusions if a colouring by S(E) is given that has the value (1,0,0) on the first strand and whose coordinates generate E, where E has 2(mu-1) generators over a field of characteristic 0 | `order_eq_of_colouring`, `quotient_of_colouring` |
| the same if a fixed point with z(A_1) = z(C_1) = 0 is given whose values generate E | `order_eq_of_fixedFamily`, `quotient_of_fixedFamily` |
| such a colouring or point with r generators gives the factor (t+1)^floor(r/2) of V; for r = 2 nu this is the "if" half of Proposition 7.1(c) combined with (b) | `X_pow_dvd_of_colouring`, `X_pow_dvd_of_fixedFamily` |
| for every closed braid, V = (-2)^(mu-1) at t^(1/2) = 1 and V = 2^(mu-1) at t^(1/2) = -1 | `jones_eval_one`, `jones_eval_neg_one` |
| if (t+1)^(mu-1) divides V, then the order is mu-1 and the quotient W exists | `not_X_pow_dvd`, `odd_coeff_of_X_pow_dvd`, `exists_quotient` |
| the reflections: involution, invariance of the form, facts (i) to (iii) of Section 5.1 | `Super.refl_refl`, `Super.form_refl`, `Super.refl_isPt`, `Super.refl_conj`, `Super.refl_injective` |
| Lemma 5.1: formula (11) for all places and both signs of a crossing; the coordinates of the second point; the points p_i determine the A_i, C_i, and every sequence of points occurs | `Super.pp_act`, `Super.second_point`, `Super.pp_injective`, `Super.pp_surjective` |

The group with one generator for each strand and exactly the relations (H1) is `closedBraidGroup w`; its generators satisfy (H1) (`strandGen_closed`). By a classical theorem of Artin it is the group of the closure of `w`; this is not proved in Lean.

**Not proved in Lean:** that this group is the link group, and that its generators on one component are conjugate; the theorems of Alexander, Reidemeister, Milnor and Stallings; Section 3 of the paper, and so Corollary 1.1; Lemmas 4.1 and 4.2, formula (14) and the linear parts (12), which the formal proof replaces by other arguments; Proposition 7.1(a) and the "only if" half of (c); Section 8; everything from Section 9 on.

The work in Lean showed that the proof of Lemma 5.2 does not need finite 2-groups. Version g of the paper uses this shorter proof.

## Build

`build.py` compiles the files. It runs inside a container in which `/proj` is this folder and `/pkgs` is the folder with the packages, where Mathlib is already compiled. `build.sh` starts this container without network and with a memory limit. The final statements are in `CheckSlice.lean`.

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

The script limits the build to 6 GB of memory and to 1500 seconds; both were enough for us. On 29 December 2026 it took about three and a half minutes on sixteen cores of a laptop. On a slower computer set a longer time, for example `LEAN_TIME_LIMIT=1h`. The other settings are explained at the top of `build.sh`. The output goes to `logs/rebuild.log`, so our logs are not replaced.

**4. Read the result.** The script ends with the exit code 0 and prints `ALL OK 167 of 167`, 0 lines with the word `sorry`, 80 statements with a list of axioms, and the axioms `Classical.choice Quot.sound propext`. `logs/clean-theorem-D.log` is the log of our first build from an empty folder, and `logs/rebuild-2026-12-29.log` is the log of a build with the present `build.sh` in this folder. Both contain the same statements and the same axioms. The word `sorry` marks a proof that was left out in Lean, so there must be none. The three axioms `propext`, `Classical.choice` and `Quot.sound` are the standard axioms of Lean, on which Mathlib rests; a proof that was left out would appear in the lists as the axiom `sorryAx`. Warnings in the log about style or old names do not matter.

## The logs

`logs/clean-theorem-D.log` has its name from the time when Theorem 1 was Theorem D of paper G. It lists the axioms of all statements in the table above. All lists contain only `propext`, `Classical.choice` and `Quot.sound`.

`AuditSlice.lean`, in this folder and not in `src`, was built separately by the check of the formal statements, after the build and with its results. It proves that the hypotheses of the formal theorem hold for the braid word sigma_1^3 on three strands, whose closure is the split union of a trefoil and an unknot. To compile it, run `lean AuditSlice.lean` with a `LEAN_PATH` that contains the folder `build` and the compiled packages. The output is `logs/AuditSlice.log`.

## Files

| Files | Content |
|---|---|
| Minors, Fock, CutTrace, Expansion, Braid, Coefficients, Main, Exists, Tests, Check | the Jones polynomial, the Burau matrix and the group H. The same files as in the folder `lean` of papers F and G. |
| Weil, LickorishMillett, Level, Moves, Reach, PrimeThree, Final, Families, Chen, Sharp, SharpLevel, CheckThree | the proofs for paper F, the same files as there. The files for Theorem 1 use `Families`. |
| Value | the number of components, the values at t^(1/2) = 1 and -1, the quotient |
| Grassmann, Count, Regular, Linear, Point, Letter, Word, Operators, Slice | the lower bound for the order from a point that the braid fixes |
| Supersphere, Colouring | the reflections, the points p_i, Lemma 5.1 |
| Existence, Meridians | the existence of the colouring (Lemma 5.2) and the final theorems `order_eq_of_condM` and `quotient_of_condM` |
| TwoGroup, Pole | two steps of the proof in the paper that the formal proof does not use |
| CheckSlice | the final statements, the list of axioms, and the braid without crossings as an example |

To compare the formal theorem with the paper, read the definitions `LinkData` (Meridians), `CondM` and `grpAct` (Existence), `numComponents` (Value) and `IsExpansion` (Main). The formal statements were compared with the text of paper G, version g, in a separate check by an AI system that had not taken part in the formalisation. No person has done this yet.

In the comments, `LEAN1` means the first ten files of the table, and "the paper" can also mean the working notes for the proof: "Theorem 1" is Theorem 1 of this paper, "Lemma 1", "Lemma 2", "Lemma 3" and "Lemma 4" are Lemmas 4.1, 4.2, 5.1 and 5.2. "Theorem D" is Theorem 1.
