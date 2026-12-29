# Large files that are not included

The smaller extracts of public tables that are not included are listed in `README.md`, in the section "Public tables that are not included".

Paths are those of the original collection of files. Put a rebuilt file under `outputs/` at its path, and `verify.py` will use it.
The census of prime knots is by B. Burton, https://people.smp.uq.edu.au/BenjaminBurton/knots/. It is third-party data and is not copied.
The eleven files that we used, with their checksums, are listed in `code/census-check/census.sha256`; they were downloaded on 22 and 23 December 2026:

| file | bytes | file | bytes |
|---|---|---|---|
| `all_3-12.tar.bz2` | 56,782 | `18a-hyp.csv.bz2` | 224,616,171 |
| `all_13-16.tar.bz2` | 42,936,438 | `18n-hyp.csv.bz2` | 1,330,480,533 |
| `17a-hyp.csv.bz2` | 42,988,648 | `18n-satellite.csv.bz2` | 3,262 |
| `17n-hyp.csv.bz2` | 192,132,546 | `19a-hyp.csv.bz2` | 1,172,428,405 |
| `17n-satellite.csv.bz2` | 1,275 | `19n-hyp.csv.bz2` | 9,263,097,165 |
| | | `19n-satellite.csv.bz2` | 8,446 |

In the commands, `SEEDS` means `tail -n +2 | cut -d, -f1,2`, which keeps the name and the knot signature of each knot.

## Needed by `verify.py`

| file | size | what it is | how to rebuild it |
|---|---|---|---|
| `knot-tables/twist/anchored/seeds_all_upto16.csv` | 98 MB | all 1,701,935 prime knots with at most 16 crossings | unpack `all_3-12.tar.bz2` and `all_13-16.tar.bz2`, then `for f in 3-12/*.csv 13-16/*.csv; do tail -n +2 "$f" \| cut -d, -f1,2; done` |
| `knot-tables/census/seeds_17n.csv` | 383 MB | non-alternating knots with 17 crossings | `bzcat 17n-hyp.csv.bz2 \| SEEDS` |
| `knot-tables/census/seeds_17a.csv` | 108 MB | alternating knots with 17 crossings | `bzcat 17a-hyp.csv.bz2 \| SEEDS` |
| `deploy-lengths/parts18/knots18-00.csv.gz` to `-10` | 111 MB each | the 39,866,095 non-alternating knots with 18 crossings, dealt in turn into eleven files | `bzcat 18n-hyp.csv.bz2 \| SEEDS \| awk '{ print \| sprintf("gzip > knots18-%02d.csv.gz", (NR-1) % 11) }'` |
| `knot-tables/tangle-all/rest_of_knots18-00_and_01.csv.gz` | 51 MB | the lines of files 00 and 01 that the later run read | `(zcat knots18-00.csv.gz \| tail -n +2790001; zcat knots18-01.csv.gz \| tail -n +2580001) \| gzip` |
| `vendor/braids-project/MagmaCheck.m` (put it under `code/`) | 8 KB, third party | the braids of Gibson, Williamson and Yacobi | from https://github.com/geordw/braids-project |

The order of the lines in the two files made with `gzip` matters for the checks; the compressed bytes need not be the same as ours.

## Not needed by `verify.py`

| file | size | what it is | how to rebuild it |
|---|---|---|---|
| `knot-tables/braids3/all_upto14.csv` | 20 MB | closed 3-braids with full twists | `three-braids all 14 10 THREADS` |
| `knot-tables/census/jones_*.csv` and `families_*.csv` | 6 GB and more | Jones polynomials read by the counts modulo 2 and 3 | `sig-jones < SEEDS_FILE > jones_NAME.csv`, and `jones-scan` with its option for families |
| `found/lengths-2026-12-23/`, `found/lengths-laptop-2026-12-24/` | about 320 MB together | raw output of test (a) | `row-all-lengths` on the lists of knots |
| the Jones polynomial tables of Maguire's thesis | several GB | input of `table-gcd` | download as cited in the paper |
