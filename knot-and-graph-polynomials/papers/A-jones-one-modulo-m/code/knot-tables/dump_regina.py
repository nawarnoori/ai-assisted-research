# Paper A uses this for the comparison of the two census programs. How to run it: see README.md of the paper folder.
"""Write the Jones polynomial of every knot in the given tables, as computed by Regina.

Run inside the SageMath container:
    sage -python /work/dump_regina.py WORKERS FILE [FILE ...] > polynomials.txt

Each output line is `name,lowest power of t|coefficients`, the same form that the Rust
program jones-scan writes with --dump, so the two outputs can be compared line by line
after sorting. This is how the Rust program is checked.
"""

import bz2
import csv
import multiprocessing
import sys

sys.path.insert(0, "/work/pylib")


def dump_batch(rows):
    import regina
    lines = []
    for name, signature in rows:
        polynomial = regina.Link.fromKnotSig(signature).jones()
        # Regina writes the polynomial in x with x^2 = t, so every exponent is even.
        low, high = polynomial.minExp(), polynomial.maxExp()
        coefficients = [str(polynomial[exponent]) for exponent in range(low, high + 1, 2)]
        lines.append(f"{name},{low // 2}|{' '.join(coefficients)}")
    return lines


def batches(paths):
    for path in paths:
        opener = bz2.open if path.endswith(".bz2") else open
        with opener(path, "rt", newline="") as handle:
            rows = []
            for row in csv.DictReader(handle):
                rows.append((row["name"], row["knot_sig"]))
                if len(rows) == 5000:
                    yield rows
                    rows = []
            if rows:
                yield rows


if __name__ == "__main__":
    with multiprocessing.Pool(int(sys.argv[1])) as pool:
        for lines in pool.imap_unordered(dump_batch, batches(sys.argv[2:])):
            print("\n".join(lines))
