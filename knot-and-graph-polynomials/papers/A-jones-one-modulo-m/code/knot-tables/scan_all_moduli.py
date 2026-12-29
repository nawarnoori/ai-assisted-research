# Paper A uses this for the second program for the Jones polynomials of the census, based on Regina (census results). How to run it: see README.md of the paper folder.
"""Look through knot tables for knots whose Jones polynomial is trivial modulo ANY number.

Run inside the SageMath container, with Regina installed in /work/pylib:
    sage -python /work/scan_all_moduli.py WORKERS OUTPUT.csv FILE [FILE ...]

Each FILE is a knot table, either plain (.csv) or compressed (.csv.bz2).

scan_parallel.py tests one fixed number. This script tests every number at once. For each
knot it takes the Jones polynomial V and computes the largest whole number g that divides
every coefficient of V - 1. The knot's Jones polynomial is 1 modulo m exactly when m divides
g, so g answers the question for all m together. Every knot with g of 2 or more is written
to OUTPUT.csv with the kind "one".

It also records a weaker property with the kind "single term": every coefficient except
one is divisible by some number g of 2 or more, and that one coefficient is not the
constant term. Then V is a single power of t modulo g. (The remaining coefficient is
automatically 1 modulo g, because the coefficients of a Jones polynomial add up to 1.)

The script prints a progress line every five million knots and, for each file, the number
of knots read, which must equal the number of knots the table is published as having.
"""

import bz2
import csv
import math
import multiprocessing
import sys
import time

sys.path.insert(0, "/work/pylib")

BATCH = 20000


def check_batch(rows):
    """Return the recorded knots in one batch of (name, knot signature) pairs."""
    import regina
    found = []
    for name, signature in rows:
        polynomial = regina.Link.fromKnotSig(signature).jones()
        if polynomial.isZero():
            continue
        # Regina writes the polynomial in a variable x with x^2 = t, so the constant term
        # is the coefficient of x^0 in both ways of writing it.
        exponents = list(range(polynomial.minExp(), polynomial.maxExp() + 1))
        coefficients = [int(str(polynomial[exponent])) for exponent in exponents]

        # Largest number dividing every coefficient of V - 1.
        divisor = 0
        for exponent, coefficient in zip(exponents, coefficients):
            divisor = math.gcd(divisor, coefficient - 1 if exponent == 0 else coefficient)
        if 0 not in exponents:
            divisor = 1   # V - 1 then has the coefficient -1 at the constant term.
        if divisor >= 2:
            found.append((name, signature, "one", divisor, 0, str(polynomial)))

        # Largest number dividing every coefficient except the one at each position.
        # before[i] is the gcd of the coefficients to the left of position i, and after[i]
        # the gcd of those to the right, so each position costs one more gcd.
        count = len(coefficients)
        before = [0] * (count + 1)
        for index in range(count):
            before[index + 1] = math.gcd(before[index], coefficients[index])
        after = [0] * (count + 1)
        for index in range(count - 1, -1, -1):
            after[index] = math.gcd(after[index + 1], coefficients[index])
        for index in range(count):
            if exponents[index] == 0 or coefficients[index] == 0:
                continue
            rest = math.gcd(before[index], after[index + 1])
            if rest >= 2:
                found.append((name, signature, "single term", rest, exponents[index], str(polynomial)))
    return len(rows), found


def batches(path):
    opener = bz2.open if path.endswith(".bz2") else open
    with opener(path, "rt", newline="") as handle:
        rows = []
        for row in csv.DictReader(handle):
            rows.append((row["name"], row["knot_sig"]))
            if len(rows) == BATCH:
                yield rows
                rows = []
        if rows:
            yield rows


def main():
    workers, output_path, paths = int(sys.argv[1]), sys.argv[2], sys.argv[3:]
    started = time.time()
    grand_total = recorded = 0
    next_report = 5_000_000
    with open(output_path, "a", newline="") as output, multiprocessing.Pool(workers) as pool:
        writer = csv.writer(output)
        for path in paths:
            total = 0
            for count, found in pool.imap_unordered(check_batch, batches(path)):
                total += count
                grand_total += count
                for line in found:
                    writer.writerow(line)
                    recorded += 1
                output.flush()
                if grand_total >= next_report:
                    print(f"progress: {grand_total} knots after {time.time() - started:.0f} seconds, "
                          f"{recorded} lines recorded", flush=True)
                    next_report += 5_000_000
            print(f"done: {path}: {total} knots, {recorded} lines recorded so far, "
                  f"{time.time() - started:.0f} seconds", flush=True)
    print(f"all files done: {grand_total} knots, {recorded} lines recorded", flush=True)


if __name__ == "__main__":
    main()
