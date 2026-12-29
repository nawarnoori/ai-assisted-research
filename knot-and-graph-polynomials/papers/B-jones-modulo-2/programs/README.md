# Programs of the two referees of the additions in version f

Both referees are AI agents. The programs use only Python 3 and its standard library, except the last part of `R17_4_count.py`, which also needs NumPy. Run a program from any folder with `python3 programs/NAME.py`; its saved output is in `NAME.out`. None of them uses the code of the paper. `R14_lib.py` and `R17_lib.py` contain functions that the others use.

| Program | Result that it tests |
|---|---|
| `R16_tests.py` | The first referee's tests of all additions. Part 1: freeness of N (remark in Section 5.1). Part 2: Proposition 1.3. Part 3: Corollary 3.7. Part 4: the values at i and at the sixth root of unity in Proposition 5.4. Part 5: Proposition 5.1 over the field with 9 elements. Part 6: the lifts R + fG in Section 1. |
| `R17_1_braids.py` | The remark in Section 5.1: the maps S_1 and S_2, the group N, and that the braids with 518 and 416 letters are not trivial |
| `R17_2_classes.py` | Proposition 1.3: all 256 residues, and the Arf invariant for 28,593 closed braids that are knots |
| `R17_3_families.py` | Corollary 3.7: ten knots for each of the eight reference polynomials |
| `R17_4_count.py` | Proposition 5.4 for all primes from 5 to 199, and for p = 2 and 3 |
| `R17_5_fields.py` | The text after Proposition 5.1: vectors over the fields with 4, 9 and 25 elements |
| `R17_6_lift.py` | The lifts R + fG in Section 1 |

"R14_4_misc.out" in a comment of `R16_tests.py` is an earlier output that is not included. `R17_4_count.py` contains the same test.
