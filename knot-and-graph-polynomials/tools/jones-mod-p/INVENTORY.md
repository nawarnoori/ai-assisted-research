# The programs this package grew out of

The project wrote many programs that compute Jones polynomials. This list says what each one does, and whether this package replaces it. Paths are those of the working folder. The paper folders under `release/papers/` keep the exact programs that produced the papers' numbers. Speeds without a mark are measured in `BENCHMARKS.md`; "not recorded" means that no speed was written down.

In the column "Here", **yes** means that the package does the same job, **part** means that it does the general step, and **no** means that the program stays a special program.

## Jones polynomials of tables and single links

| Program | What it computes | Input | Method | Speed, one core | Used for | Here |
|---|---|---|---|---|---|---|
| `knot-tables/jones-scan/src/main.rs` (`jones-scan`), `src/bracket.rs` | exact V; knots with V = 1 modulo some m, or with one coefficient not divisible by m | `name,knot signature` | bracket, crossing by crossing | see `BENCHMARKS.md` | paper A, census up to 19 crossings | yes: `scan --property special` |
| `src/bracket_wide.rs`, `src/bin/sig-jones.rs` | the same V for up to 64 crossings | `name,knot signature` | the same | not recorded | paper A checks; paper B, table of polynomials | yes: `jones --lines sig` |
| `src/bin/big-bracket.rs` | bracket modulo two primes near 2^31, for large diagrams | `name,` and a planar diagram code | the same, modular | not recorded | paper A, checks of glued knots | yes: `jones --lines pd --mod M` |
| `src/bin/table-gcd.rs` | largest m with V = 1 modulo m | published polynomials | reads V, computes nothing | not recorded | paper A, comparison with the Dartmouth tables | no |
| `scan.py`, `scan_parallel.py`, `scan_all_moduli.py`, `scan_units.py` in `knot-tables/` | the same as `jones-scan` | knot tables | the Regina library | about 5,500 knots of 16 crossings a second (from the project's notes) | paper A, first scans | yes: `scan` |
| `bracket_check.py` | V of 17nh_1956596 | planar diagram code in the file | sum over all 2^n states | not recorded | paper A | test vector |
| `paper-B/code/state_sum.py` | exact V | planar diagram code | bracket, crossing by crossing | not recorded | paper B | yes: `jones --pd` |

## Closed braids

| Program | What it computes | Input | Method | Speed, one core | Used for | Here |
|---|---|---|---|---|---|---|
| `jones_check.py` | V of closures of 4-strand braids | words in the file | Temperley–Lieb, exact | not recorded | paper A | yes: `jones --braid` |
| `ideas/modulo-3-2026-12-25/M6_jones.rs` | V modulo 3^39, its expansion at t = −1, the numbers d, k and level | `NAME N LETTERS` | Temperley–Lieb module of matchings | see `BENCHMARKS.md` | paper D | part: V, d and the expansion with `jones --more`; the "level" and "symbol" are special to paper D |
| `ideas/modulo-3-2026-12-25/M7_bracket.rs` | the expansion at t = −1 for braid, plat and pretzel closures | `NAME TYPE LETTERS` | state model on tensor powers | not recorded | paper D, referee check | no; it stays an independent check |
| `ideas/model-guided-search-2026-12-25/G1_score.rs` | how far V − 1 is from 0 modulo 2, 3, 4, 5 and 7 | `FAMILY N LETTERS` | the code of `M6_jones.rs` | not recorded | search pilot, in no paper | part: V only |
| `ideas/modulo-3-2026-12-25/M3_coset_search.rs`, `M3_coset_necklaces.rs`, `deploy-braid3/` (`braid3`) | all 5-strand words of one 3-move class, V modulo 3, small spans | length and class | Temperley–Lieb over F_3 with bit masks; one word for each rotation | see `BENCHMARKS.md` | paper D | yes: `braid-search --class`; the statistics of orders at t = −1 are not printed |
| `src/bin/three-braids.rs` | 3-strand knots with V = 1 modulo some m, with any number of full twists | length and twists | trace of the 2 × 2 Burau matrix | not recorded | paper A | no: the formula for full twists is special to 3 strands and much faster there |

## Searches with a special structure

These use the bracket as one step of a larger argument. The package does not replace them.

| Program | What it does | Used for |
|---|---|---|
| `src/bin/montesinos-scan.rs`, `ideas/scripts-conjectures/montesinos_ends.rs` | Montesinos knots, from the brackets of rational tangles | paper A; conjectures |
| `src/bin/plat-collisions.rs`, `plat-orbits.rs`, `plat-deep.rs` | pairs of 3-bridge tangles with equal vectors modulo p | paper A |
| `src/bin/twist-search.rs`, `twist-fast.rs`, `anchored-twist.rs`, `anchored-fast.rs`, `twisted-scan.rs` | rows of crossings put in place of crossings of table knots | paper A |
| `src/bin/row-families.rs`, `row-families-57.rs`, `row-all-lengths.rs`, `tangle-all.rs` | one crossing replaced by whole families of tangles, for all lengths at once | paper A; counts modulo 2, 3, 5 and 7 |
| `src/bin/adjacent-scan.rs`, `pair-scan.rs`, `site-scan.rs`, `tangle-scan.rs`, `src/rational.rs` | crossings at which knots can be glued | paper A |
| `burau-search/`, `src/bin/burau-order.rs`, `ideas/scripts-representation-theory/burau-sieve/` | 4-strand braids whose Burau matrix is trivial or of finite order modulo p | paper A |
| `D8_search_p.rs`, `D8_cusp.rs`, `D3_scan.rs` in `ideas/new-directions-2026-12-25/` | words in a free subgroup of the braid group; other experiments | background of paper B |

## Programs that read finished polynomials

`D8_census.rs`, `M9_census.rs`, `size_of_v.rs`, `census_statistics.rs`, `determinant_histogram.rs` and `state_circles.rs` collect statistics for papers B, C and D and for conjectures. They read lists like the output of `scan --property all`. The steps they share (reduction modulo m, the expansion at t = −1, the number d, mirror images) are functions of `src/laurent.rs`.
