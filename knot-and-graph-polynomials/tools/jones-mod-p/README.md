# jones-mod-p

This copy is the state of 29 December 2026 and is kept for the record; the maintained library is at https://github.com/nawarnoori/jones-polynomial, where it has the name `jones-polynomial`. A review on 30 December 2026 found that this copy gives a wrong polynomial, without a message, modulo a number that is not a power of 2 for a link with more than about 130 components without crossings (for example `jones --braid "" --strands 200 --mod 5`), and that it prints a meaningless polynomial for some bad input, such as a planar diagram code that cannot be drawn in the plane or the text `s1^2` as a braid word. `CHANGELOG.md` of the maintained library lists all corrections.

Fast Jones polynomials of closed braids and link diagrams, over the integers and modulo m. The package is a Rust library with three programs:

- `jones` prints the polynomial of one link, or of a list of links.
- `scan` goes through a table of knots and prints those whose polynomial has a requested property.
- `braid-search` goes through all braid words of a given length, up to the obvious symmetries.

Long runs of `scan` and `braid-search` can be stopped and continued.

## Build and test

You need Rust with cargo (tested with version 1.100). No other packages are needed.

    cargo build --release      # the programs are then in target/release
    cargo test                 # builds, then checks for about a second

## Examples

    $ target/release/jones --braid "1 1 1"
    t + t^3 - t^4

    $ target/release/jones --sig rabcdefgahijklhmndckjnopeblimqgfpoqNOwUYc-l14-p --more
    1 - 5t + 15t^2 - 30t^3 + 45t^4 - 55t^5 + 60t^6 - 55t^7 + 45t^8 - 30t^9 + 15t^10 - 5t^11
    components: 1
    expansion at t = -1: [361, -2160, 6270, -11550, 14875, -13960, 9685, -4945]
    V = 1 modulo 5 and its divisors, and modulo nothing else
    d: 0

    # all knots of a census table with V = 1 modulo 5, on 8 threads; may be stopped and started again
    bzcat 17n-hyp.csv.bz2 | target/release/scan --property one:5 --threads 8 --out hits.txt

    # 5-strand words with 24 letters in the 3-move class of Chen's link: small spans modulo 3
    target/release/braid-search --strands 5 --length 24 --class chen --property span:10:3 --threads 6

Every program explains its options with `--help`.

## Conventions and formats

- The unknot has V = 1. The letter i of a braid word is the i-th generator and −i its inverse. The word 1 1 1 closes to the right-handed trefoil.
- A **planar diagram code** has four arc numbers for every crossing, anticlockwise, starting with the arc that arrives on the lower strand. KnotInfo and Regina use the same convention. Brackets, commas and the letter X are ignored. A component that lies above everything it meets has no direction in such a code; `src/diagram.rs` says how one is chosen.
- A **knot signature** is the code in the second column of Burton's census tables (B. A. Burton, *The next 350 million knots*, 2020). It encodes one knot with at most 63 crossings.
- Polynomials in lists are written `LOWEST POWER|COEFFICIENTS`, so `1|1 0 1 -1` is t + t³ − t⁴. A link with an even number of components has half powers, for example `1/2|-1 0 -1`.

## Limits

- Integer coefficients: about 130 crossings. The program chooses numbers that are proved to be large enough (see `coefficient_bits` in `src/contract.rs`) and refuses larger input.
- Modulo m, for m up to 2³¹: about 2,000 crossings.
- Diagrams: at most 25 strand ends may be open at once while the crossings are handled. Closed braids in the Temperley–Lieb algebra: at most 12 strands.
- `braid-search`: at most 10 strands, and at most 60 letters and strands together. In practice the number of words sets the limit.

## How it works

`src/contract.rs` opens the crossings of a diagram one after another and keeps one polynomial for every way in which the open ends can be joined. `src/braid.rs` lets the letters of a braid word act on the Temperley–Lieb algebra. `src/search.rs` lists the braid words. The head of each file explains the method and why it is fast. `BENCHMARKS.md` compares the speed with the project's earlier programs.

## Use in the papers

The papers' numbers were produced by the earlier programs, which lie unchanged in the papers' folders, with one exception: the table of the search in Remark 21.4 of Paper F (its file `outputs/braid_search_reducible_class.txt`) was made with the program `braid-search` of this package, and for 20 and 24 letters with a faster copy of it, which lies in the folder of Paper F. The fault that the first paragraph describes needs a link with more than about 130 components and cannot occur in that search, which has 5 strands; the corrected library gave the same counts for 6 to 20 letters. This package does the same steps faster, and gave equal output wherever it was compared (see `BENCHMARKS.md`).

| Paper | Step | Earlier program | Here |
|---|---|---|---|
| A, knots with V = 1 modulo m | census of all knots up to 19 crossings | `jones-scan` | `scan --property special` |
| B, V modulo 2 | table of polynomials of knots; the state sum | `sig-jones`, `state_sum.py` | `scan --property all`, `jones --pd` |
| C, end coefficients | statistics start from lists of polynomials | `sig-jones` | `scan --property all` |
| D, V modulo 3 | V and its expansion at t = −1 for braids; the 5-strand search | `jones_near_minus_one.rs`, `necklace_search.rs` | `jones --lines braid`, `jones --more`; `braid-search --class` |

`INVENTORY.md` lists all earlier programs, and those that were not generalised.

## Speed in short

One core of a laptop, compared with the project's earlier programs. Details and commands are in `BENCHMARKS.md`.

| Workload | Before | After |
|---|---|---|
| 299,999 knots with 17 crossings, exact | 8.4 s | 1.8 s |
| 10,000 random braids, 5 strands, 60 letters, exact | 11.7 s | 0.27 s |
| 500 random braids, 8 strands, 60 letters, exact | 12.7 s | 0.04 s |
| 5-strand search with 24 letters in the class of Chen's link | 229 s | 33 s |
