# The Jones polynomial of slice links

`paper-H-draft-2026-12-27m.pdf` is the paper (version m). Its source is `paper.tex`, with one file for each section in the folder `sections`.
`supplement-old-proofs.pdf` (source `supplement/old-proofs.tex`) contains our first proofs of Theorems 2 and 3 and of formula (4) in Theorem 5, and some details.

## What the paper claims

Let L be a link with components K_1, ..., K_mu, V_L its Jones polynomial, and W_L the quotient of V_L by the Jones polynomial of the trivial link with mu components. Condition (M) means that all Milnor invariants of L vanish, those with repeated indices and the linking numbers included. It holds for boundary links and for links that bound disjoint smooth or locally flat discs in the 4-ball or in a rational homology ball.

- **Theorem 1 (order):** under (M), V_L vanishes at t = -1 to the order mu-1 exactly, and W_L is a Laurent polynomial in t with integer coefficients, with W_L(1) = 1 and W_L(-1) odd.
- **Theorem 2 (slice links):** W_L(-1) is congruent to the product of the V_{K_i}(-1) modulo 32, and to 1 modulo 8.
- **Theorem 3 (vanishing Milnor invariants):** under (M), W_L minus the product of the V_{K_i} is divisible by (t-1)^4 (t^2+t+1)(t^2+1). So the congruence modulo 32 holds.
- **Theorem 4 (pairs):** under (M), the difference of the two sides is, modulo 128, the sum of the same differences for the pairs of components. The number 128 is optimal.
- **Theorem 5 (two components, without (M)):** if V_L(-1) = 0, the linking number is 4k with an integer k, and W_L(-1) is congruent to V_{K_1}(-1) V_{K_2}(-1) + 4(lambda - k) + 8k^2 modulo 32, where lambda is the generalised Sato-Levine invariant of Kirk and Livingston. For linking number 0 the correction is 16 times the parity of mu-bar(1122)/4.
- **Theorem 6:** the same kind of rule for any number of components with linking numbers 0.
- **Proposition 7.1:** bounds for the order between nu/2 and nu for links in general, where nu is the first Betti number of the double branched cover.
- **Proposition 8.1:** maximal Alexander nullity does not imply the order mu-1. This refutes Part 3 of Conjecture 1.3 of du Preez, Silva, Yu and Gong.
- **Proposition 12.1:** Theorem 5 in terms of the Alexander polynomial of the double branched cover.
- **Proposition 13.1:** two links that show that the converse of the divisibility in Theorem 1 is false. This fact is not claimed as new: it follows from a theorem of Sakuma (1988) and from an example of Eisermann (2009).

- **Section 13.3:** two smoothly concordant links with 3 components for which the orders are 2 and 1. So the answer to Eisermann's Question 7.10 is no for the Jones polynomial. It is a short consequence of an example of Sakuma. Nothing is shown for the other polynomials V_N of the question.

For ribbon links Theorems 1 and 2 are Eisermann's. The method of Theorems 2 to 6 is Nikkuni's. Section 1.3 of the paper gives the credit in detail. The paper answers Questions 7.1 and 7.8 (for boundary links) of Eisermann and Question 4.3 of Suzuki in the problem list of 2012. For Question 4.4 of Suzuki it explains how the negative answer follows from results of Sakuma and of Eisermann.

The algebraic part of Theorem 1 has been proved in the proof assistant Lean 4 for closures of braid words; `lean/README.md` contains the table of the statements.

## Compile

`sh compile.sh` runs LaTeX three times for the paper and three times for the supplement in the Docker image `texlive/texlive:latest-small`, without network, and copies the results to the two PDFs. The supplement reads the numbers of the paper from `build/paper.aux`, so the paper must be compiled first.

## Verify

`python3 verify.py` prints PASS or FAIL for each check. It needs Python 3 (no further packages) and `g++`, and takes about three minutes on one core. `python3 verify.py 7` uses the number 7 as the seed.
All samples have fixed sizes, so the same seed gives the same links and the same output on every run, except for the times. The output of our run is `verify-output.txt`. No proof depends on the random checks.

| Statement | What is checked |
|---|---|
| Lemmas 2.1, 2.2 | the relations, exact, for 2 to 5 strands; the trace formula on 150 random closed braids |
| Lemmas 4.1, 4.2, 5.1, formula (9) | exact, with three programs |
| Proposition 7.1(c) | the invariant functions in the proof |
| Theorem 1 | the order for 600 ribbon links, 1700 links obtained by infection, and 105 doubles and fusions |
| Proposition 8.1 | components, crossings, order, and Alexander nullity at random values for the five links; the printed words agree with the diagrams that the programs use; the bands of the three fused links |
| Lemma 11.1 | more than 700 closed braids with 2 components, about 200 of them with linking number not 0 |
| Theorem 5 | the factorisation with Q(1) = k^2 and Q_0(1) = a_3/4, and the congruence, for about 600 closed braids and 211 pretzel links with linking numbers between -16 and 16; the congruence for linking number 0 on 433 pretzel links, 522 closed braids, 200 stacks and 600 further links |
| Lemma 9.2(a), Theorem 6 | about 640 links with 3 components; the sum of the a_3 is 0 for most of them, and 4, -4, 8 or -8 for about 25 |
| Lemma 9.2(b), Theorems 3 and 4 | the factorisations for every set S on 375 links with (M); the numbers W(-1) for about 2200 links with (M) in nine families |
| Theorem 2 | the congruence modulo 8 for ribbon links; both congruences for 40 links that bound locally flat discs |
| Lemmas 12.2 to 12.4, Proposition 12.1 | 317 and 211 pretzel links with the formula for Seifert manifolds; about 150 doubles with the Alexander polynomial computed from the diagram; 2000 random polynomials |
| Section 13.1 | all examples, with the three parallels that show that 128 is optimal |
| Proposition 13.1 | both links: W, the linking number, the first Milnor number, the Conway polynomial |
| Lemmas S7.1, S8.1 to S8.6, Section S8.4 | random string links; the ranks and a basis of the lattice of rank 3; the table of the four string links |

## The larger runs (Section 15.1)

| Statement | Runs |
|---|---|
| Theorem 1 | 35,295 random ribbon links; 1700 links obtained by infection; 472 doubles and fusions; and further links in two separate checks |
| Theorems 3 and 4, Lemma 9.2(b), first set | `R6_t2_many`: 129,736 links with (M) and 2 to 4 components; output `R6_t2_out.txt` |
| the same, second set | `R4_t3_M_links.py` (1,500 links) and `R4_t7_infections.py` (22,358, 12,694 and 3,259 links with 2, 3 and 4 components), together 39,811 |
| the congruences alone, earlier runs | 112,853 links with (M), for the congruences modulo 32 and 64 of version f (`T1_*`, `T2_*`, `T5_*`) |
| Theorem 5 | `R6_t1_two`: 366,924 links with two components and V(-1) = 0; output `R6_t1_out.txt`. `R4_t1b_lk.py` and `R4_t4b_rule.py`: 949 links with linking number not 0 |
| Theorem 6 | `R6_t2_many`, family 9: 130,807 links with 3 and 4 components |
| formula (4), earlier runs | `M1_*`, `M2_*`, `M5_*` |

Many links in these samples repeat. The output files give the numbers of distinct values.

## The folder `programs`

Each set of programs was written separately from the others. In the comments "referee" means a check by an AI agent, and not a referee of a journal.

| Programs | Purpose |
|---|---|
| `S1_*`, `S4_*`, `E_lemmas.py` | Theorem 1, written with the first version of the proof |
| `S2_*` | Theorem 1, independent check |
| `T1_*`, `T4_*` | congruences, written with the first version of the proof |
| `T2_*`, `T5_*` | congruences, two independent checks |
| `M1_*`, `M3_*` | formula (4), written with the first proof |
| `M2_*`, `M4_*`, `M5_*` | formula (4), two independent checks (`M5_*` in Rust) |
| `R4_*` | independent check in which the short proofs were found |
| `R6_*` | independent check of the short proofs (in Rust, except `R6_t4_series.py`) |
| `V10_bands.py`, `V9_diagram.py` | written in the checks of versions g and h: `f294` without its last two crossings is `BDbor`, by 130 checked elementary moves; output `V10_bands.out` |
| `J_sakuma.py` | written for version j: the parallels of the Hopf link and of the Whitehead link in Section 13.2; output `J_sakuma.txt` |
| `L_concordance.py` | written for version l: the concordant links of Section 13.3, each polynomial computed in two ways; output `L_concordance.txt` |
| `G_check.py` | written for version g; it uses `T5_lib.py` and computes the Conway polynomial from the Burau matrix |

The `.txt` files are outputs of our runs. Run the commands inside `programs`. First compile the programs in C++, for example `g++ -O2 -std=c++17 -o T1_w T1_w.cpp`, and in the same way `S1_order`, `S2_bracket`, `T1_delta`, `T2_eval` and `T5_bracket`. The programs in Rust are compiled with `rustc -O -A warnings -o R6_t1_two R6_t1_two.rs`, and in the same way the others.

| Statement | Command | Output |
|---|---|---|
| Lemma 5.1 by hand, formula (9) | `python3 E_lemmas.py` | `E_lemmas.txt` |
| Lemma 5.1, first program | `python3 S1_quandle.py 4` | `S1_quandle.txt` |
| Lemmas 4.1, 4.2, 5.1, second program | `python3 S2_symbols.py 3 40 1` | `S2_symbols.txt`, `S2_symbols_n4.txt` |
| Lemma 4.2 | `python3 S1_generating.py` | `S1_generating.txt` |
| Proof of Proposition 7.1(c) | `python3 S4_invariant.py` | `S4_invariant.txt` |
| 1700 infected links | `./S1_order < S1_infect_in.txt`, `./S1_order < S1_infectband_in.txt` | `S1_infect.txt`, `S1_infectband.txt`, `S1_mod32.txt` |
| 472 doubles and fusions | `./S2_bracket < S2_tests_1.links`, and so on | `S2_tests_1.txt`, and so on |
| Counterexamples: diagrams, order, Milnor numbers | `python3 S2_refute.py .`, `./S2_bracket < S2_refute.links`, `python3 S2_three.py . 3` | `S2_refute.txt`, `S2_three.txt` |
| Counterexamples: exact bracket, nullity, Milnor numbers | `python3 S4_links.py BDwhitehead,fuse3Wh10 --exact`; `python3 S4_milnor.py BDwhitehead 8` | `S4_links.txt`, `S4_links_exact.txt`, `S4_milnor.txt` |
| Theorems 3 to 6, Proposition 12.1 | `python3 G_check.py two 5` (parts `two`, `three`, `sublinks`, `examples`, `pretzel`, `words`; the number is the seed) | |
| Theorem 5, factorisation | `./R6_t1_two 1 1 1000` (seed, family 1 to 4, number) | `R6_t1_out.txt` |
| Theorems 3, 4 and 6 | `./R6_t2_many 1 1 1000` (seed, family, number; family 9 is for Theorem 6) | `R6_t2_out.txt` |
| mu-bar(1122) and a_3 | `./R6_t3_milnor` | `R6_t3_out.txt` |
| Optimality of 128 | `python3 R4_t8_example.py` | `R4_t8_out.txt` |
| Congruences, first set | `python3 T1_gen.py <family> 1 1500 18 > a.links`; `./T1_w 3 < a.links > a.out`; `python3 T1_check.py a.out` | `T1_check.txt` |
| Congruences, first check | `python3 T2_gen.py`, `T2_gen2.py`; `./T2_eval delta < a.links > a.out`; `python3 T2_check.py a.out` | `T2_check.txt` |
| Congruences, second check | `python3 T5_test.py rib2 12000 11` | `T5_out_rib2_11.txt`, and so on |
| Lemma 9.2(b) | `python3 T5_order.py rib3 150` | `T5_order.txt` |
| Alexander polynomial from the diagram | `./T1_delta 14 300 < a.links > d.txt`; `python3 T1_delta.py d.txt a.out 0` | |
| Pretzel links | `python3 T5_montesinos.py` | `T5_montesinos.txt` |
| The three pretzel links in Section 12 | `./T1_w 3 < T4_pretzel.links > T4_pretzel.out`; `python3 T4_pretzel.py T4_pretzel.out` | `T4_pretzel.txt` |
| Examples in Section 13.1 | `./T1_w 3 < T4_examples.links` | `T4_examples.out`, `T5_examples.txt`, `T4_eisermann.txt` |
| Lemma S7.1 | `python3 T4_reversal.py 4000 > a.links`; `./T1_w 3 < a.links` | |
| Section S8.2, Lemma S8.4(a) | `python3 M1_lie.py` | `M1_lie.txt` |
| Lemmas S8.1, S8.3, S8.4(a) | `python3 M1_check.py 6000 2` | `M1_check.txt` |
| Lemma S8.2 | `python3 M3_repair.py 4000 7`; independent: `python3 M4_lemmaA.py` | `M3_repair.txt`, `M4_lemmaA.txt` |
| Lemmas S8.4(b), S8.5, S8.6, Section S8.4 | `python3 M1_stack.py 14 400 6000`; independent: `python3 M2_steps.py` | `M1_stack.txt`, `M2_steps.txt` |
| Formula (4), first set | `python3 M1_gen.py br 150000 11 18 > a.links`; `./T1_w 3 < a.links > a.out`; `python3 M1_test.py a 0.05` | `M1_test_*.txt` |
| Formula (4), independent checks | `python3 M2_test.py pretz 1500 11`; `sh M5_run.sh` | `M2_out_*.txt`, `M5_*.txt` |

The comments and messages of the programs keep the names of the working notes and of earlier versions. The most important ones: in the `S1_` and `S2_` programs "Lemma 1" is Lemma 4.1, "Lemma 2" is Lemma 4.2, "Lemma 3" is Lemma 5.1. In the `T4_` and `T5_` programs "Lemma 3" is Lemma 9.2(b), "Lemma 4", "Lemma 5", "Lemma 6" are Lemmas 12.2, 12.3, 12.4, "Proposition 7" is Proposition S5.1, and "Theorem C" or "C" is Theorem 4. In the `R4_` and `R6_` programs A1, A3 are Theorem 5 for linking number 0 and for every linking number, A2 is Theorems 3 and 4, and A4 is Lemma 3.3; other numbers there are those of version f, an earlier version that is not included. `E_lemmas.py` uses the numbers of paper G, version h: its "Lemma 11.1" is Lemma 5.1. In the `M1_` to `M5_` programs "Theorem" is formula (4) and "Lemma A" is Lemma S8.2.

## Programs that need more than this folder

We found no program in the folder `programs` that needs a file from outside this folder. They need Python 3, `g++` and, for the programs in Rust, `rustc`. The Lean proofs need the libraries that `lean/README.md` names.
