# Speed, compared with the project's earlier programs

Measured on 25 December 2026 on a laptop with an Intel Core i9-14900HX and Rust 1.100, with the default build (`cargo build --release`). The earlier programs were built with their own release settings.

**The laptop was busy with other work** (load 15 to 25 on 32 hardware threads), and all runs had the lowest priority. So the single-core figures are processor time, on one fixed core, and each is the smallest of five runs with old and new taking turns. The figures should be read as accurate to about 20 percent. The project allowed six cores for this work, so there are no figures for eight.

## Results

| Workload | Before | After | Factor | Output compared |
|---|---|---|---|---|
| 299,999 knots with 17 crossings, exact V, one core | 8.39 s | 1.82 s | 4.6 | all 1,000,000 polynomials of the larger file equal, byte for byte |
| 200,000 knots with 19 crossings, exact V, one core | 7.05 s | 1.42 s | 5.0 | all 200,000 equal, byte for byte |
| 1,000,000 knots with 17 crossings, six threads, elapsed time, best of three | 4.98 s | 1.08 s | 4.6 | the same file |
| 10,000 random braids, 4 strands, 60 letters, one core | 3.77 s | 0.12 s | 31 | d and the 3-adic sizes of the coefficients at t = −1 equal for all |
| 10,000 random braids, 5 strands, 60 letters, one core | 11.7 s | 0.27 s | 43 | the same |
| 500 random braids, 8 strands, 60 letters, one core | 12.7 s | 0.043 s | about 290 | the same |
| 5-strand knots with 24 letters in the class of Chen's link, V modulo 3, one core | 229 s (one run) | 33 s (best of two) | 6.8 | the same set of polynomials with span at most 10, up to mirror image |

Two workloads have no earlier program that does the same job. All 4-strand words with 13 letters whose closure is a knot, tested for V = 1 modulo 5, take 1.1 s on one core (2,229,003 polynomials). The 5-strand words with 12 letters take 5.3 s (4,664,501 polynomials).

Notes on the comparison:

- The earlier braid program, `M6_jones.rs`, works modulo 3^39 and also analyses the result, which takes a small part of its time. It does not print V. So the comparison uses the numbers it prints. In addition, the two routes of the new package, by braid and by diagram, gave the same integer polynomials on all 20,500 words.
- In the last row the earlier program, `braid3`, visits 193,188,259 words and computes 50,083,245 polynomials. The new one visits 38,301,584 words and computes 9,642,399, because it also uses the symmetries described below. It does not print the statistics that `braid3` collects.

## What made the difference

1. **Diagrams: one cell for every fourth power of A.** All powers in one weight leave the same remainder modulo 4, so three quarters of the old cells were always zero. With coefficients of 16 bits, which are proved to be enough for knots with up to 18 crossings, a weight takes 64 bytes instead of 1,536.
2. **Diagrams: joinings in one machine word.** The old program used a 60-byte key in a general hash table.
3. **Diagrams: a better order of the crossings.** The rule is the old one, but several starting crossings are tried and the best is kept. With all starts tried, the number of joinings went down from 94 to 66 for each 17-crossing knot, on average. The search for a start stops when it costs more than it can save.
4. **Braids: most states stay in place.** After division by A, a letter changes only the states with a cup where it acts, 14 of 42 on five strands.
5. **Braids on six or more strands: use the diagram.** It handles the crossings in a better order than that of the word.
6. **Search: more symmetries.** Besides rotations and commuting letters, words are compared with their reverse, their mirror image and the braid turned over, letter by letter while they are built. This leaves about a fifth of the words.
7. **Search: the last letter is free of matrix work.** Its effect is a sum of two closures that all words with the same beginning share.

## What did not help

- Compiling for the processor at hand (`RUSTFLAGS="-C target-cpu=native"`): about 40 percent faster for long exact braids on five strands, and no clear gain for table scans. The default build is therefore the portable one.
- Trying every starting crossing for small knots: the search then took longer than it saved.
- An early exit for the question "is V = 1 modulo m" was not built. Closing a word is already shared among its neighbours, and a table knot takes only about 6 microseconds, reading and printing included.

## Commands

`TABLE17` and `TABLE19` are the first 1,000,001 and 200,001 lines of Burton's files `17n-hyp.csv` and `19n-hyp.csv` (with the header line); the first row of the results uses the first 300,000 lines of `TABLE17`.

    python3 random_braids.py 4 60 10000 > b4.txt      # also: 5 60 10000 > b5.txt, 8 60 500 > b8.txt

    # before                                            # after
    jones-scan 1 --dump < TABLE17                       scan --property all < TABLE17
    jones-scan 6 --dump < TABLE17                       scan --property all --threads 6 < TABLE17
    M6_jones 1 < b5.txt                                 jones --lines braid < b5.txt
    braid3 run 24 chen 256 0 end 1 OUT                  braid-search --strands 5 --length 24 --class chen --property span:10:3

    braid-search --strands 4 --length 13 --property one:5
    braid-search --strands 5 --length 12 --property one:5

Each single-core command ran under `taskset -c 12 nice -n19`, timed with the shell's `time`.
