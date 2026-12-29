# Benchmarks

Measured on 25 December 2026 on a laptop with an Intel Core i9-14900HX, with g++, `-O3 -march=native`, at the lowest priority, while about 15 other processes were running.
So the times can vary by about a quarter. The task limited us to six cores, so there is a column for six and none for eight. "Before" is the fastest older program for the
work: program E (`W_gen.cpp`) for the lists with f, and `betti9` for the homology.

## Before and after

Processor time on one core, and time on the clock with six processes or threads, in seconds.

| Work | Graphs found | Before, one core | After, one core | Factor | Before, six | After, six |
|---|---|---|---|---|---|---|
| rank 7, all sizes, largest \|f\| | 174,037 | 7.13 | 0.17 | 42 | 1.46 | 0.03 |
| rank 8, all sizes, largest \|f\| | 3,840,246 | 125.2 | 5.88 | 21 | 27.0 | 0.90 |
| rank 9, smaller class 16, largest \|f\| | 2,094,667 | 499.2 | 20.6 | 24 | 106.5 | 2.94 |
| rank 8, all sizes, homology with all certificates | 3,840,246 | 136.0 | 10.5 | 13 | 29.4 | 2.13 |
| rank 8, all sizes, only the largest b | 3,840,246 | 136.0 | 6.6 | 21 | 29.4 | 1.58 |

| Rank 10, smaller class 18, 26,438,207 graphs | Processor time | Clock |
|---|---|---|
| before: `betti9`, stored log, ten processes | 3.94 core-hours | about 24 minutes, calculated |
| after: `homology --mode full`, six threads | 0.34 core-hours | 206 seconds |
| after: `homology --mode largest`, six threads | 0.16 core-hours | 96 seconds |

One process needs 8 MB of memory, and 45 MB in the case of rank 10 with all certificates.

## The outputs are the same

| Compared | Result |
|---|---|
| different graphs by canonical form, program E against `enumerate`: rank 7, rank 8, rank 9 with smaller class 16 | same sets of 43,038, of 989,807 and of 986,286 keys |
| number of sets and largest \|f\| for each pair of class sizes, program E against `kappa` | same for all 24, 32 and 2 pairs |
| all eleven columns of the homology table for rank 8 (largest b, certificates, degrees, ...), `betti9` against `homology` | same for all 32 pairs |
| rank 10, smaller class 18, against the stored results | same number of graphs, same largest b (68 and 55), same number of graphs without a certificate (567) |

Canonical forms were computed by this package for both sides, because program E prints no key of its own.

## Commands

Before (the sources are in the folder of Paper C and in the project's folder `deploy-betti9`):

    g++ -O3 -march=native -std=c++20 W_gen.cpp -o W_gen
    g++ -O3 -march=native -std=c++20 betti9.cpp -o betti9
    for n in $(seq 8 15); do ./W_gen fast 8 $n 99 0 1; done          # rank 7: n from 7 to 13
    ./W_gen fast 9 16 99 0 1
    ./betti9 run 8 all 0 1 b8.txt
    # six processes: parts 0 to 5 of 6 with xargs -P 6. For the lists of graphs: 0 in place of 99

After:

    bin/kappa --rank 7 --threads T --out k7            # T = 1 or 6
    bin/kappa --rank 8 --threads T --out k8
    bin/kappa --rank 9 --sizes 16 --threads T --out k9
    bin/homology --rank 8 --threads T --out h8
    bin/homology --rank 8 --mode largest --threads T --out hl8
    bin/homology --rank 10 --sizes 18 --parts 512 --threads 6 --out h10       # also with --mode largest
    bin/enumerate --rank 9 --sizes 16 --threads 6 --out e9; bin/merge --different list9 e9

## Where the gain comes from

The method of search is that of program E. The changes are these; the proofs are in `README.md`.

1. **Fewer conditions (rule C).** Program E keeps the condition N(e) ⊄ N(g) for all ordered pairs of chords, up to 380 for 20 chords. Pairs of neighbouring tree edges are enough.
2. **Tables for each chord system by set operations.** Program E compares all pairs of arcs with each other for each system. Now the sets are formed from fixed tables, and the row of a pair only when the pair is used.
3. **Chord systems that cannot occur are left out while they are generated (T1, T2).** For rank 10 with 18 chords 150,228 systems remain of 6,646,728.
4. **Components in place of elimination.** The rank is read from the components of H. When the rank is reached, all pairs that join two components are removed at once.
5. **Rules A and B** end branches early.
6. **Fast bound for b.** `--mode largest` computes the Betti numbers only if an upper bound is above the largest value so far.

One size, with the search alone in seconds (program E needs 20.2 seconds for the second case, its f included):

| | no T1, T2, A, B | with A, B | with T1, T2 | all rules |
|---|---|---|---|---|
| rank 7, n = 13: steps of the search | 237,617 | 47,441 | 64,946 | 32,876 |
| rank 7, n = 13: seconds | 0.13 | 0.02 | 0.03 | 0.01 |
| rank 8, n = 14: steps of the search | 2,794,727 | 1,678,379 | 2,336,087 | 1,631,798 |
| rank 8, n = 14: seconds | 1.07 | 0.48 | 0.83 | 0.45 |

So points 1, 2 and 4 give most of the gain in the search itself (20.2 to 1.07 seconds). T1 and T2 matter more for large n, where they also shorten the list of systems.

Tried and not kept: a bound by classes of candidates that exclude each other (under 1% fewer steps, not faster); a test whether the rank R can still be reached (no fewer steps);
another order of the vertices in the homology step (no clear gain). Isomorphic repeats were not removed during the search: a graph is found 2 to 4 times, so at most this factor is left there.

## Estimate for rank 11 with smaller class 20

The bound b ≤ F_13 = 233 at genus 12 needs the largest b in this case to be at most 116. **The search was not run.** For the estimate of its time 25 of 4,096 parts were run, spread evenly:

    bin/homology --rank 11 --sizes 20 --parts 4096 --mode largest --threads 6 --first 5 --step 170 --out sample

- 1,153,940 chord systems, 3.13 seconds for each part (standard error 0.16) with six threads.
- **About 3.6 core-hours in all (standard error 0.2), that is about 36 minutes on six cores**, for roughly 370 million graphs with repeats. With all certificates I expect two to three times as much; this was not sampled.
- For comparison, program E with `betti9` needed 3.94 core-hours for the step before (rank 10, smaller class 18).
- The sample says nothing about the largest b of the whole case. A claim in the paper would also need a list from a program of another kind (program C), which this package does not make faster.
