# Large files that are not included

All of these are only needed for the count in Section 5.2. They come from the census of prime knots by B. Burton, https://people.smp.uq.edu.au/BenjaminBurton/knots/, which is downloaded from that page and not copied here.

First build the program that computes Jones polynomials from knot signatures:

    (cd code/census/jones-scan && cargo build --release --bin sig-jones)
    SIG=code/census/jones-scan/target/release/sig-jones

| file | size | what it is | how to rebuild it |
|---|---|---|---|
| `seeds_all_upto16.csv` | 98 MB | name and signature of all 1,701,935 prime knots with at most 16 crossings | unpack `all_3-12.tar.bz2` and `all_13-16.tar.bz2`, then `for f in 3-12/*.csv 13-16/*.csv; do tail -n +2 "$f" \| cut -d, -f1,2; done > seeds_all_upto16.csv` |
| `seeds_17a.csv` | 108 MB | the same for the alternating knots with 17 crossings | `bzcat 17a-hyp.csv.bz2 \| tail -n +2 \| cut -d, -f1,2 > seeds_17a.csv` |
| `jones_upto16.csv` | 113 MB | their Jones polynomials | `$SIG < seeds_all_upto16.csv > jones_upto16.csv` |
| `jones_17a.csv` | 151 MB | Jones polynomials, 17 crossings, alternating | `$SIG < seeds_17a.csv > jones_17a.csv` |
| `jones_18a.csv` | 762 MB | Jones polynomials, 18 crossings, alternating | `bzcat 18a-hyp.csv.bz2 \| tail -n +2 \| cut -d, -f1,2 \| $SIG > jones_18a.csv` |
| `jones_19a.csv` | 4.0 GB | Jones polynomials, 19 crossings, alternating | `bzcat 19a-hyp.csv.bz2 \| tail -n +2 \| cut -d, -f1,2 \| $SIG > jones_19a.csv` |

The two archives for 3 to 16 crossings are `all_3-12.tar.bz2` and `all_13-16.tar.bz2` on the same page. The program `sig-jones` uses one core, so the files for 18 and 19 crossings take hours; the input can be split into parts that run side by side.
