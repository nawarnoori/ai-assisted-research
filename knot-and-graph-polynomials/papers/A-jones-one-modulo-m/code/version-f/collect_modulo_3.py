"""Collects the set P_0 of Section 7.3: Jones polynomials modulo 3 of width at most 10, without connected sums.

Run in the joined tree (see README.md), in the folder knot-tables, after the files census/jones_*.csv, reduced_1[89]n_part0?.csv
and families_*.csv have been made (see LARGE-FILES.md); it takes about seven minutes:
    python3 -I code/version-f/collect_modulo_3.py > outputs/version-f/polynomials_modulo_3.txt
Each line has the lowest power of t and the coefficients. The set contains the mirror images. checks.py reads the result.
The reading is that of census/jones_modulo_p_windows.py.
"""
import csv
import glob
import sys

WIDTH = 10
found = set()


def add(low, digits):
    values = digits.strip("0")
    if values and len(values) <= WIDTH + 1:
        low += len(digits) - len(digits.lstrip("0"))
        found.add((low, values))
        found.add((-(low + len(values) - 1), values[::-1]))


for name in ("upto16", "17", "17a", "18a", "19a"):
    with open(f"census/jones_{name}.csv") as file:
        for line in file:
            low, coefficients = line.rstrip("\n").rsplit(",", 1)[1].strip('"').split("|")
            add(int(low), "".join(str(int(c) % 3) for c in coefficients.split()))
for path in sorted(glob.glob("census/reduced_1[89]n_part0?.csv")) + sorted(glob.glob("census/families_*.csv")):
    with open(path) as file:
        for prime, low, digits, _ in csv.reader(file):
            if prime == "3":
                add(int(low), digits)
print("# lowest power of t, coefficients modulo 3 (Section 7.3, the set P_0)")
for low, digits in sorted(found, key=lambda x: (len(x[1]), x)):
    print(low, digits)
print(len(found), "polynomials", file=sys.stderr)
