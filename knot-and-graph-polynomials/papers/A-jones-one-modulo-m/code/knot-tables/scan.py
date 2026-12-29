# Paper A uses this for the second program for the Jones polynomials of the census, based on Regina (census results). How to run it: see README.md of the paper folder.
"""Look through a table of knots for ones whose Jones polynomial is 1 modulo a number.

Run inside the SageMath container, with Regina installed in /work/pylib:
    sage -python /work/scan.py MODULUS FILE.csv [FILE.csv ...]

Each file is one of Benjamin Burton's knot tables: one knot per row, with its name, a "knot
signature" that Regina can turn back into a diagram, and other fields. For every knot the
script asks Regina for the Jones polynomial and reduces its coefficients modulo MODULUS. A
knot is a hit if what remains is the constant 1. Mirror images need no separate check: the
mirror image's polynomial is the same with the variable inverted, and 1 stays 1.

It prints every hit, and for each file a line with how many knots were read and how long it
took. Hits are checked again afterwards with our own Python code, which shares nothing with
Regina.
"""

import csv
import sys
import time

sys.path.insert(0, "/work/pylib")
import regina  # noqa: E402


def is_one_modulo(polynomial, modulus):
    """True if every coefficient is 0 modulo `modulus` except the constant term, which is 1."""
    if polynomial.isZero():
        return False
    for exponent in range(polynomial.minExp(), polynomial.maxExp() + 1):
        coefficient = int(str(polynomial[exponent])) % modulus
        if coefficient != (1 if exponent == 0 else 0):
            return False
    return True


def main():
    modulus = int(sys.argv[1])
    total = hits = 0
    for path in sys.argv[2:]:
        started = time.time()
        count = 0
        with open(path, newline="") as handle:
            for row in csv.DictReader(handle):
                link = regina.Link.fromKnotSig(row["knot_sig"])
                if is_one_modulo(link.jones(), modulus):
                    hits += 1
                    print(f"HIT modulo {modulus}: {row['name']} {row.get('dt_name', '')} "
                          f"signature {row['knot_sig']} jones {link.jones()}", flush=True)
                count += 1
        total += count
        print(f"{path}: {count} knots in {time.time() - started:.1f} seconds", flush=True)
    print(f"done: {total} knots, {hits} hits modulo {modulus}")


if __name__ == "__main__":
    main()
