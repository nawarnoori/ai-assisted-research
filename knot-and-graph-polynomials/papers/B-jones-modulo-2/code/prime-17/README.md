# The search modulo 17 and the check of the remark in Section 5.1

| File | Content |
|---|---|
| `G1_search.rs` | the search for words in a and b that map the line of a vector v to itself |
| `G1_run.sh`, `G1_run_all.sh` | the scripts that ran it for the six vectors, each in four parts |
| `G2_check.py` | an independent check of the remark: the braid u modulo 2, the words with 518 and 416 letters, the braid of Gibson, Williamson and Yacobi modulo 5 |

The outputs are in `../../outputs/prime-17`. To repeat one part of the search and the check:

    rustc -O G1_search.rs -o G1_search
    ./G1_search 17 15 20 0 4 "0:1" "0:1,1:1" "1:16,2:9"
    python3 -I G2_check.py

The arguments are the prime, the length of the stored words, the length of the words that are compared with them, the part, the number of parts, and the coordinates of v. The first run stores all reduced words of length at most 15 and compares those of length 16 to 20 with them, so it covers all lengths up to 35. The run for the first vector went to 21, that is, to length 36. All six vectors took about 15 core-hours.

Every output file reports 0 coincidences inside the table and 0 stabilisers from the stream. In a file name, `i4c8k0` means z = 1 + c t^k (t - i) with i = 4, c = 8, k = 0, and `km1` means k = -1.

As a test, `./G1_search 2 8 10 0 1 "0:1" "0:1,1:1" "2:1"` finds the words that exist modulo 2 for the vector of Section 3 (`G1_search_test_modulo_2.out`).

The scripts are unchanged copies. They call `run-capped.sh`, a small script that limits memory and time, which is not included, and they write the outputs next to the program. The note `G1-prime-17.md` in their comments is not included either.
