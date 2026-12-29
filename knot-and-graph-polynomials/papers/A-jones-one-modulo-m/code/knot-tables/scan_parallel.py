# Paper A uses this for the second program for the Jones polynomials of the census, based on Regina (census results). How to run it: see README.md of the paper folder.
"""Look through a large compressed knot table for knots whose Jones polynomial is 1 modulo a number.

Run inside the SageMath container, with Regina installed in /work/pylib:
    sage -python /work/scan_parallel.py MODULUS WORKERS FILE.csv.bz2

This does the same check as scan.py, for the tables that are too large to do on one core.
The file is read while still compressed, so it never has to be unpacked on disk. The rows
are handed out in batches to WORKERS processes. The script prints every hit, a progress line
every five million knots, and at the end the number of knots read, which must equal the
number of knots the table is published as having.
"""

import bz2
import csv
import multiprocessing
import sys
import time

sys.path.insert(0, "/work/pylib")

BATCH = 20000


def check_batch(job):
    """Return the hits in one batch of (name, knot signature) pairs."""
    import regina
    modulus, rows = job
    hits = []
    for name, signature in rows:
        polynomial = regina.Link.fromKnotSig(signature).jones()
        is_one = not polynomial.isZero()
        if is_one:
            for exponent in range(polynomial.minExp(), polynomial.maxExp() + 1):
                coefficient = int(str(polynomial[exponent])) % modulus
                if coefficient != (1 if exponent == 0 else 0):
                    is_one = False
                    break
        if is_one:
            hits.append((name, signature, str(polynomial)))
    return len(rows), hits


def batches(path, modulus):
    with bz2.open(path, "rt", newline="") as handle:
        rows = []
        for row in csv.DictReader(handle):
            rows.append((row["name"], row["knot_sig"]))
            if len(rows) == BATCH:
                yield modulus, rows
                rows = []
        if rows:
            yield modulus, rows


def main():
    modulus, workers, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    started = time.time()
    total = hits = 0
    next_report = 5_000_000
    with multiprocessing.Pool(workers) as pool:
        for count, found in pool.imap_unordered(check_batch, batches(path, modulus)):
            total += count
            for name, signature, polynomial in found:
                hits += 1
                print(f"HIT modulo {modulus}: {name} signature {signature} jones {polynomial}", flush=True)
            if total >= next_report:
                print(f"progress: {total} knots after {time.time() - started:.0f} seconds, {hits} hits", flush=True)
                next_report += 5_000_000
    print(f"done: {path}: {total} knots in {time.time() - started:.0f} seconds, {hits} hits modulo {modulus}", flush=True)


if __name__ == "__main__":
    main()
