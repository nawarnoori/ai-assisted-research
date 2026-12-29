# The first coefficient of the Jones polynomial at t = -1 and the Bianchi-Massey tensor of the double branched cover

`paper-G-draft-2026-12-27q.pdf` is the paper (version q). `supplement-second-proof.pdf` contains a second, independent proof of Theorem C, which was the proof in versions a to m; its source is in the folder `supplement`. Its source is `paper.tex`, with one file for each section in the folder `sections`.
It is a companion to paper F (`../F-jones-and-colourings`, version n). It restates lemmas from paper F in Section 2.2, and Appendix A repeats their proofs. So it can be read without paper F, with one exception: Theorem 7.13 on greatest common divisors quotes Propositions 8.3 and 13.2 of paper F without proof.

## What the paper claims

Let L be a link, Sigma its double branched cover, nu the first Betti number of Sigma, and |Tors| the order of the torsion of H_1(Sigma; Z).
Write the Jones polynomial as a power of t^(1/2) times c_0 + c_1(t+1) + c_2(t+1)^2 + ... with integers c_j. By paper F, c_j = 0 for j < nu/2.

- **Theorem A (nu = 2j) and Theorem A':** c_j is |Tors| times the top coefficient of Q^j/j!, up to sign, where Q is a sum of one explicit term for each crossing of a closed braid. Theorem A' gives the sign through the signature: the limit of V/(t+1)^j at t^(1/2) = i.
- **Theorem B (nu = 2j-1):** a similar formula with a sum over crossings and a sum over pairs of crossings, also with the sign (Section 4.6).
- **Theorem C:** Q = 12 R on H^1(Sigma; Z), where Sigma has the orientation lifted from S^3 and R is the Bianchi-Massey tensor of Crowley and Nordstrom. R is given by linking numbers of the curves in which dual surfaces intersect. So for even nu = 2j the limit is (-12)^j i^sign(L) |Tors| times the top coefficient of R^j/j! (Corollary 1.2), and |c_j| depends only on Sigma. The proof reduces the theorem to nullity 2, where it follows from theorems of Garoufalidis and Lescop and from Theorem A'.
- **Consequences:** the values of |c_1| for nu = 2 are the multiples of 12; for nu = 4 the number 24 divides c_2, and 48 does if |Tors| is odd; for the torus links T(2k,2km) the coefficient is m^k (2k)!/k! (a special case of a theorem of Sakuma from 1988); R is an invariant of concordance, also by locally flat annuli.
- **Theorem 7.8 (concordance):** for concordant links of even nullity 2j the coefficients c_j are both 0, or they have, after division by i^sign(L), the same sign, and their quotient is the square of a quotient of odd integers. So a link with nu = 2 modulo 4 and c_(nu/2) not 0 is not concordant to its mirror image (Corollary 7.10; Example 7.11).
- **Remark 7.12:** the order of vanishing at t = -1 is not an invariant of concordance. This answers Eisermann's Question 7.10 for the Jones polynomial, but not for the polynomials V_N with N at least 3. We did not find this answer in print; it is a short consequence of Sakuma's example.
- **Theorem 7.13 (divisibility):** the greatest common divisor of the c_j for all links of nullity 2j is 6*2^j, and 3*4^j for those with |Tors| odd. This uses two propositions of paper F that are not proved here.
- **Proposition 8.3:** if R = 0, then the order of vanishing at t = -1 is at least 2 nu/3, rounded up, and this is attained for every nu by an explicit link (Proposition 8.8). Proposition 8.3 was Theorem D in versions a to c. The paper quotes the exact order mu-1 for links with vanishing Milnor invariants from paper H, as Theorem 1.1, for comparison only.

For nu at most 2 the values were known, with their sign (Mullins; Garoufalidis with formulas of Lescop). For certain parallel links of every nullity the value was known, with its sign if the two boundary curves of each band are oriented in parallel (Sakuma 1988). The tensor R was known. Section 10 of the paper gives the credits.
Section 9 contains conjectures and questions only.

For closures of braid words, Theorems A and B have also been proved, up to sign, in the proof assistant Lean 4. Section 12 says what was proved there and what was not; more detail is at the end of this file. The Lean source is in the folder `lean`, with its own `README.md`, the file with the final statements (`CheckLead.lean`) and the log.

## What moved to paper H

Theorem D, Corollary 1.1, Propositions 13.1 and 14.1 of version h, their proofs, tests and Lean files are now in paper H (`../H-slice-links`), "The Jones polynomial of slice links". Its `README.md` has a table of the old and new numbers. The numbers of all theorems, lemmas, remarks, equations and sections in Sections 1 to 8 are as in version h, except that Theorem 1.1 is now the statement quoted from paper H. The later sections have new numbers: 15 to 19 are now 9 to 13.

## Compile

`sh compile.sh` runs LaTeX three times for the paper and three times for the supplement in the Docker image `texlive/texlive:latest-small`, without network, and copies the results to the two PDFs.

## Verify

`python3 verify.py` prints PASS or FAIL for each check. It needs Python 3 (no further packages) and `g++`, and takes five to fifteen minutes on one core, depending on the machine. `python3 verify.py 7` uses the number 7 as the seed for the random links.
The random parts test fixed numbers of links, so the same seed gives the same links and the same output on every run, except for the times. The output of our run is `verify-output.txt`. No proof depends on the random checks.

| Statement | What is checked |
|---|---|
| Theorems A, A', B | exact values with sign on about 350 random closed braids with nullity 0 to 6, against the Jones polynomial computed from planar matchings |
| Theorem C | Q = -12 R on triangulated double branched covers, entry by entry, in the orientation of the program; and that this orientation is the opposite of the one in the paper, so that Q = 12 R there |
| Proposition 7.1 | the attained values 12, 24 and 48; the divisibility on random links; the greatest common divisor 12 |
| Proposition 7.2 | 8 torus links T(2k,2km) and 6 torus links T(2h+1,2m(2h+1)) |
| Lemma 8.2, Proposition 8.3 | links made of discs joined by bands (ribbon links), and links with Q = 0 that need not be slice |
| Theorems A', B, signs | exact values with sign, from one basis of the lattice on both sides, for 160 links with nullity 1 to 4 and their mirror images |
| Theorem 7.8, Lemma 7.7 | 300 pairs of concordant links with nullity 2 and 4 and coefficients that are not 0; the counterexample for nullity 1 in Remark 7.12 |
| Remark 7.12 | two concordant pairs of links with different orders at t = -1: order, nullity, torsion, signature, the formula of Remark 4.4 with Delta computed from the fundamental group, and Theorem B |
| Section 10.2 | Sakuma's formula with its sign for parallel links of the Hopf link |
| Example 7.11 | nullity, torsion, linking numbers, signatures and the two values 24 and -24 |
| Lemma 8.7 | the link L_E: nullity 3, |Tors| = 1, Q = 0, order 2, 288 |
| Theorem 7.13 | the divisibility on random links with nullity 2, 4 and 6; the common divisors for nullity 4 and 6 from torus links |
| Lemma 2.2 | the two equations and their proof, crossing by crossing, on 200 random closed braids; exact |

## The folder `programs` (Section 11)

The programs `K1_*` were written with the first version of the proofs, the programs `K2_*` in an independent check, without use of the first ones. `V_torus.py` was written for the check of version a, and `G_orientation.py` with version b. `E_lemmas.py` was written with version e. It checks Lemma 2.2, and also two calculations that are now in paper H; its names for them, Lemma 11.1 and Section 10.2, are those of version h. Each `.txt` file is the output of our run.
Run the commands inside `programs`. Before the first `K2_` program, compile `g++ -O2 -std=c++17 -o K2_jones K2_jones.cpp`. The `K1_` programs need numpy.

| Statement | Command | Output |
|---|---|---|
| Theorems A, A', B, first set | `python3 K1_test.py 2 500 7` and `python3 K1_test.py 3 500 9` | `K1_test_7.txt`, `K1_test_9.txt` |
| Named links | `python3 K1_first.py 100` | `K1_first.txt` |
| Torus links, ribbon links, nullity 3 with Q = 0 | `python3 K1_special.py` | `K1_special.txt` |
| Greatest common divisor 12 | `python3 K1_int.py`, `python3 K2_int.py` | `K1_int.txt`, `K2_int.txt` |
| Convention of the signature | `python3 K2_calib.py` | `K2_calib.txt` |
| Theorems A', B, second set | `python3 K2_test_AB.py 101 540 7`, `python3 K2_test_AB56.py 77 420` | `K2_test_AB_7.txt`, `K2_test_AB56.txt` |
| Theorem C | `python3 K2_test_C2.py 11 900`, `python3 K2_test_C.py 1 5 fixed` | `K2_test_C2.txt`, `K2_test_C.txt` |
| Theorem C, sign | `python3 G_orientation.py` | `G_orientation.txt` |
| Torus links from the closed formula | `python3 V_torus.py` | `V_torus.txt` |
| Proposition 8.3, concordance | `python3 K2_test_D.py 10 240` | `K2_test_D.txt` |
| Attained values | `python3 K2_values.py 4 200` | `K2_values.txt` |
| Lemma 2.2 | `python3 E_lemmas.py` | `E_lemmas.txt` |
| Remark 7.12 and Sakuma's formula with sign, written with version p | `python3 P_pair.py` | `P_pair.txt` |
| Remark 7.12, the check of the second checker (library `Q1_lib.py`) | `python3 Q1_three_components.py`, `python3 Q1_invariants.py`, `python3 Q1_bands.py L 3`, `python3 Q1_bands.py K3 5`, `python3 Q1_search.py 3 16`, `python3 Q1_search.py 4 12` (needs numpy) | `Q1_three_components.txt`, `Q1_invariants.txt`, `Q1_bands_L.txt`, `Q1_bands_K3.txt`, `Q1_search_3.txt`, `Q1_search_4.txt` |
| The same in SageMath; both runs stopped at a time limit, so the last lines are missing | `Q1_sage.sage`, `Q1_sage_three.sage` | `Q1_sage.txt`, `Q1_sage_three.txt` |

### The programs for the results that are new in version n

The programs `R9_*` belong to the agent who wrote the proofs; they use `R3_core.py`, `R3_AB.py` and `R3_tensor.py`. The programs `R11_*` belong to the second agent, who checked them; they use `R11_lib.py`, which was written from the definitions in the paper and needs numpy. Before the first `R11_` program, compile `rustc -O R11_jones.rs`. "Item 1" to "Item 7" in the programs are the seven results in the order: signs for even nullity; signs for odd nullity; short proof of Theorem C; concordance; locally flat annuli; sharpness; divisibility. In their comments "G", "F" and "H" are the three papers.

| Statement | First agent | Second agent |
|---|---|---|
| Theorems A', B with signs, Corollary 1.2 | `R9_families.py` with `pretzel 1 300`, `cables 1 500`, `boundary 1 800`, `oddnu 1 500`: `R9_pretzel.txt`, `R9_cables.txt`, `R9_boundary.txt`, `R9_oddnu.txt`; it uses `R9_chain.py` | `R11_signs.py 2 420`: `R11_signs_main.txt`; `R11_signs.py 3 430 G`: `R11_signs_nu56.txt`; conventions: `R11_calib.py`: `R11_calib.txt` |
| Remark 4.4 (nullity 1) | `R9_families.py pretzel 1 300` | `R11_nu1.py 31 100`: `R11_nu1.txt` |
| Theorem C, factor 2 in Section 6.3 | | `R11_poincare.py`: `R11_poincare.txt`; Q = 12 R with Massey products: in `R11_signs.py` |
| Lemma 6.6; Lemma 6.8 (dimensions) | `R9_planes.py 70`: `R9_planes.txt` | `R11_misc.py`: `R11_misc.txt` |
| Theorem 7.8 | `R9_concord.py 1 600`: `R9_concord.txt` | `R11_concord.py` with `13 150 2`, `11 240 4`, `12 240 6`, `14 100 1,3`: `R11_concord_nu2.txt`, `_nu4`, `_nu6`, `_odd`; `R11_satellite.py`: `R11_satellite.txt` |
| Corollary 7.10, Example 7.11 | | `R11_mirror.py 21 240`: `R11_mirror.txt`; `R11_mirror2.py 5 90`: `R11_mirror2.txt` |
| Theorem 7.13, Lemma 7.14 | `R9_div.py`: `R9_div.txt`; `R9_ring.py`: `R9_ring.txt` | `R11_div.py 41 240`: `R11_div.txt`; `R11_ring.py 3,4` and `5`: `R11_ring.txt`, `R11_ring5.txt` |
| Lemma 8.7, Proposition 8.8 | `R9_linkE.py`: `R9_linkE.txt` | `R11_misc.py`: `R11_misc.txt` |

In `R9_ring.py` and `R11_ring.py` only the path to the braid words of paper F was changed for this folder. `R9_linkE.py` and `R9_ring.py` (up to j = 4) were run again from this folder and gave the same values. The others, and `R11_ring.py` with its new path, were not run again here.

### Programs that need more than this folder

- `R9_ring.py` and `R11_ring.py` read the braid words `X1_ring_3.word`, `X1_ring_4.word` and `X1_ring_5.word` of paper F from `../../F-jones-and-colourings/programs`. These files are not included. So the values for the three links with 154, 228 and 310 letters in Section 11.4 can be repeated only if the package of paper F is unpacked next to this one, in a folder with the name `F-jones-and-colourings`. Their saved outputs are `R9_ring.txt`, `R11_ring.txt` and `R11_ring5.txt`.
- `Q1_sage.sage` and `Q1_sage_three.sage` need SageMath. The `K1_` and `R11_` programs and `Q1_search.py` need numpy, and the `R11_` programs also need the Rust compiler.
- The Lean proofs need the libraries that `lean/README.md` names.

### Results in detail

These numbers were in Section 11 of versions a to l.

- **First set, Theorems A and B:** 12,939 closed braids on 2 to 9 strands. The numbers of links for nu = 0, ..., 6 are 525, 3177, 3054, 2404, 1767, 1277 and 735; the coefficient is not 0 for 525, 3172, 1448, 1506, 477, 540 and 55 of them. As a control, a wrong factor 1/2 in one part of T was detected by the test for most links with nu = 3 and c_2 not 0. All values of c_j are compared modulo the prime 2147483629; |Tors| and the lattices are computed over the integers.
- **Second set, Theorems A' and B:** 4,377 closed braids. The convention for the signature was confirmed for 223 links with nu = 0.

  | nu | 1 | 2 | 3 | 4 | 5 | 6 |
  |---|---|---|---|---|---|---|
  | 3 to 7 strands: links | 401 | 401 | 401 | 401 | 1562 | 279 |
  | with first coefficient not 0 | 401 | 94 | 147 | 78 | 569 | 8 |
  | 6 to 8 strands, large blocks: links | | | | | 773 | 159 |
  | with first coefficient not 0 | | | | | 426 | 40 |

  In 263 of the 773 links in the third line the term with T is not 0.
- **Theorem C:** `K2_cover.py` triangulates S^3 with the closed braid along edges and glues two copies of every tetrahedron along a surface with the boundary L. The classes are matched with the colourings through the lifts of the arcs between neighbouring strands. The same result, Q = -12 R in the orientation of the program, was found for T(3,6), its mirror image, T(4,4) and T(3,12) by `K2_test_C.py`. The program draws the closure of sigma_1^2 as a Hopf link with the linking number -1 (`G_orientation.py`). For T(3,6) it finds l(ab;ab) = -1, and for T(4,4) it finds -1/2; in the orientation of the paper these are +1 and +1/2.
- **Proposition 7.1:** in a search over random closed braids all values were multiples of 24 or 48 as stated, and 24 and 48 occurred (`K2_values.py`).
- **Proposition 7.2:** 8 cases of (1) with k at most 4 and 6 cases of (2) with h at most 3 (`K1_special.py`), besides the comparison with the formula of Rosso and Jones.

The arguments are a seed and a time in seconds; for `K1_test.py` and `K2_test_AB.py` the third one is the largest number of strands. The random programs stop after the given time, so the counts depend on the machine.

The comments in the programs use the names of the working notes: "K1" is the first version of the proofs, "Paper E" is an earlier version of a part of paper F. In the `K1_` and `K2_` programs "Theorem D" means Lemma 8.2 and Proposition 8.3.

## More on the Lean part (Section 12)

- The libraries are Mathlib and TauCeti. TauCeti contains braid words, the closure of a braid word as an oriented planar diagram, and its Jones polynomial as a state sum.
- The log of the build lists the axioms of all main statements. It does not list them for three helper statements in Table 1: `redMat_mulVec_eq_zero`, `mem_leftKer_iff` and `pairT_self`. A separate check showed that these three also depend only on the three standard axioms.
- `main_theoremA`, `main_theoremA_common` and `main_theoremB` also say that the expansion exists, and that the bases or, for Theorem B, the matrices U, V, C' of formula (20) exist. `main_theoremB` gives the formula for one choice of these matrices, and `theoremB_split` gives it for every choice.
- The formal proof uses a series of its own, for which it proves the sign + in Theorem A and the sign - in Theorem B (`closedSeries_even`, `closedSeries_odd_pow`). That this series is the series V(beta) of the paper was compared by hand, letter by letter. This is not a formal theorem.
- The final statements are in `CheckLead.lean`.
