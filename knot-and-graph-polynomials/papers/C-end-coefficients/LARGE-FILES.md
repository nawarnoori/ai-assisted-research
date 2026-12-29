# Files that are not included

No file that the paper needs is larger than 20 MB. The following files were left out.

| File | Size | What it is | How to get it again |
|---|---|---|---|
| `W_out/parts/` | 291 MB | outputs of program W for ranks 10 to 12, with all printed graphs, in 780 parts; the lines without graphs are in `code/kappa-direct/results/parts-summary.txt` | `code/kappa-direct/W_queue.sh`, 9.6 core-hours |
| `keysC/`, `keysE/` | 4.5 GB together | for rank 11 with a smaller class of 20 vertices: a sorted list of 64-bit numbers, one for each different graph of a part, for the two searches. They were deleted after the comparison; its result is `code/homology-rank-11/results/compare.txt` | `code/homology-rank-11/src/D22_run.sh OUT`, about 17 core-hours |
| `T-21` | 213 MB | list of all 2,144,505 trees with 21 points; the 13,580 trees which are needed are in `code/homology-rank-11/results/trees11-21` | `D22_trees 21 > T-21`, built from `code/homology-rank-11/src/D22_trees.cpp` |
| `trees-19`, `trees-20` | 27 MB and 74 MB | lists of all trees with 19 and 20 points, stored to save time by program C with two more conditions | the program makes them itself; it stores them if the environment variable `Q_TREES` names a file prefix |
| four files `rec_*_rich1.rec` | 24 to 27 MB each | records for a numerical search of better weights; the paper does not use them | section 3 of `code/golden-ratio/D16_run.sh` |
| `Q2_rank9_from20.txt` | 6.5 MB | all graphs of rank 9 with absolute value of f at least 20, read by the recorded runs of program G | program C for rank 9 with `Q_FILTER=1 Q_MINF=20`, see `code/README.md` |
| outputs for single graphs of ranks 7 and 8 | | homology of every graph | `code/homology/`, commands in `code/README.md` |
| `code/link-table/links.txt` | 0.2 MB | extract of the tables LinkInfo and KnotInfo, made by other people | `README.md`, section "Public tables that are not included" |
| tables of prime knots with at most 12 crossings | 0.3 MB | made by B. Burton, not by this project | https://people.smp.uq.edu.au/BenjaminBurton/knots/ , archive `all_3-12.tar.bz2`; unpack it to `csv/3-12/` in a folder and give this folder to `verify.py` as `KNOT_TABLES` |
| the Python module `regina` | | Regina by B. Burton, R. Budney, W. Pettersson and others | https://regina-normal.github.io |
