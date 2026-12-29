# Inventory of the project's programs about reduced bipartite circle graphs

Written on 25 December 2026, before this package. Folders are those of the working copy of the project, not of this public copy.
"The list for rank r" means all reduced bipartite circle graphs of rank r in which every vertex has at least two neighbours.
Speeds are processor time as recorded in the project's reports, on a laptop which was busy with other work, unless a line says "measured". "Not recorded" means that I found no figure.

## Programs that list graphs and compute the largest |f|

| Program | What it computes | Method | Recorded speed | Result that used it |
|---|---|---|---|---|
| first and second program (`paper-4/code/kappa-first`, `kappa-second`, Rust) | largest \|f\|, ranks 2 to 6 | planar graphs and their cuts; circle graphs are recognised by a representation by chords or by Naji's equations | rank 6: 53 and 21 minutes on 6 threads | κ(2) to κ(6) in Paper C |
| program A (`kappa-seven-A`, from `deploy-kappa`, Rust) | largest \|f\|, rank 7 | planar graphs H with 8 points, their cuts, an exhaustive search for chords | rank 7: 1.125 core-hours | κ(7) |
| `kappa8` (`deploy-kappa8`, Rust) | the same, ranks 7 and 8 | program A with Naji's equations | rank 7: 0.20 core-hours; rank 8: 19.9 core-hours | test of κ(7) and κ(8) |
| `kappa9` (`deploy-kappa9`, Rust) | graphs with \|f\| above a threshold | program A with bounds from the numbers of vertices | rank 8, smaller class at most 14, \|f\| ≥ 28: 1.377 core-hours; rank 9, \|f\| ≥ 35: about 390 core-hours by a sample | confirmation run of κ(8) and κ(9) |
| program B (`kappa-seven-B`, C++) | largest \|f\|, rank 7 | connected graphs H, planar or not; Naji's equations | rank 7: 3.4 core-hours | κ(7) |
| program C (`kappa-list-C`, C++ with Boost) | the list, or its part with large \|f\| | trees, paths in trees, a test for planarity | rank 7: 80 seconds; rank 8: 35 minutes; rank 9 with smaller class 16: 2 hours; rank 10 with smaller class 17: 30 hours | κ(8) to κ(12), homology at ranks 2 to 8 |
| program D (`kappa-list-D`, C++) | the same | disjoint chords inside and outside a circle | rank 7: under 20 seconds | κ(8), κ(9) |
| program E (`kappa-list-E`: `S_gen.cpp`, `W_gen.cpp`, C++) | the same | the model of D; one condition is picked, one candidate is included and then excluded, so each set is found once | rank 7: 7.1 seconds (measured); rank 8: 2.1 minutes (measured); rank 9: 1.1 core-hours; rank 10 with both classes of 19: 24.7 core-hours | κ(8) to κ(12); base of `betti9` |
| programs F and G (`kappa-extend`: `W_extend.cpp`, `Q2_extend.cpp`, C++) | graphs of rank r with two adjacent vertices of degree 2 and large \|f\| | vertices are added to graphs of smaller rank; F keeps all chord diagrams, G uses Naji's equations | F: 1 to 102 seconds for a case; G: 1.1 hours for all cases | κ(10) to κ(12) |
| `X_kappa.cpp` (`check-outputs/settle-2026-12-25`, C++) | the list for ranks 6 and 7 | chords, own search of the last referee | not recorded | check of κ(6), κ(7) |
| `O_list.cpp` (`rule-test`, C++) | the list for ranks 3 to 5 without the pruning rules of A and B | direct | not recorded | test of these rules |

## Programs for the homology of the independence complex

| Program | What it computes | Method | Recorded speed | Result that used it |
|---|---|---|---|---|
| `D9_list.cpp`, `D9_homology.hpp` | b and certificates for each graph of program C, ranks 2 to 8 | deletion of vertices; samples checked by boundary matrices modulo primes | not recorded | bound b ≤ F_(g+1) up to genus 9 |
| `D11_full.cpp`, `D11_cells.hpp` | the same | second program for the deletion of vertices, lists of C | rank 7: 45 seconds | the same |
| `D11_homology.cpp` | homology of single graphs over the integers and modulo 2 and 3 | reduction of the full boundary matrices | not recorded | exact check of the graphs with the largest b |
| `betti9` (`deploy-betti9`, C++) | b and certificates while program E searches | search of E, new code for the method of D9 and D11 | rank 9: 0.91 core-hours; rank 10 with smaller class 18: 3.94 core-hours | genus 10 and 11 |
| `D17_lib.hpp`, `D17_check.cpp` | integral homology with torsion | matching of independent sets, diagonal form of the remaining matrices | not recorded | referee of genus 10 and 11 |

## Programs for pictures

| Program | What it computes | Method | Result that used it |
|---|---|---|---|
| `D12_check.py`, `D12b_check.py` | every case of the proof of the exponential bound, on many pictures | written with the proof | two-step bound |
| `D13_cases.cpp` | the same | written by the referee from the wording of the proof | the same (6,024,709 pictures, no failure) |
| `D14_cases.cpp` | the same for the improved constants | extends `D13_cases.cpp` | bound with 1677 |
| `D12c_choice.cpp`, `D16_mc.cpp`, `D18_F.cpp` | true losses of each case, searches for better weights | the first two extend `D14_cases.cpp` | open conjectures |
| `D19_check.cpp` | the statements of D16 | own code | referee of D16 |

## Which programs are independent of which

The computed statements of Paper C rest on two programs that agree. This is what the project's reports say about their independence.

- **A and B** have no common code, but both use a graph H with its cuts and most of the same rules, and the author of B had read A.
- **C against D and E** is the strongest pair. C uses trees, paths and a test for planarity; D and E use chords in a circle. There is no common code.
- **D and E** have no common code but the same model, and the author of E had read D.
- **`betti9` is not independent of E:** its search is a copy of E.
- **`kappa8` and `kappa9` are not independent of A:** they were developed from it.
- **F and G** have no common code and use different tests for circle graphs. Both start from lists of C and E.
- **D9, D11 and `betti9`** use the same method (deletion of vertices) in separate code. `D11_homology` and D17 use other methods and share no code with them.
- **D12 and D13** share no code. D14, D12c and D16 contain D13. D19 is separate.

**This package is not independent of these programs.** Its search has the model and the order of search of program E. `homology` has the method of
D9, D11 and `betti9`, its option `--exact` the method of D17, and `check-picture` contains a copy of the case checks of D13. The package is a faster replacement for E and
`betti9`. It must not be counted as a further independent confirmation of a list, and a claim that rests on "two programs" still needs one of another kind, such as program C.
