"""The program that first found the 26 missing polynomials (Section 6). It needs the tables of knots, several gigabytes,
which are not part of this folder; ../missing_polynomials.py finds the same list from a small data file.

Run from the folder that contains the folder knot-tables:  python3 first_missing.py SAVED_SET OUTPUT

The set of polynomials found is built from the prime knots up to 19 crossings from the stored lists, the
row families, mirror images, and connected sums (products) with all powers between -45 and 45.
The set is saved with pickle to SAVED_SET so that later scripts need not read the 8 GB again; if
SAVED_SET already exists it is read instead.

A polynomial modulo 3 is allowed when its remainder modulo f = t^8 - 2t^7 + ... + 1 is one of the ten
remainders of the reference polynomials of Aiello, Baader and Ferretti (Theorem 2 of arXiv 2204.12259).
Since t^36 = 1 modulo f and 3, a polynomial is shifted by a multiple of 36 before the remainder is taken.
For each width w from 7 to 10 and each lowest allowed power a from -30 to 13, the script lists every
allowed polynomial with all powers in [a, a + w] that is not in the set.
"""
import csv
import glob
import itertools
import os
import pickle
import sys

P = 3
LARGEST = 10
ROOT = "knot-tables"
saved, output = sys.argv[1], sys.argv[2]


def add_poly(found, low, values):
    found.add((low, values))
    found.add((-(low + len(values) - 1), values[::-1]))


def build():
    found = set()
    for path in ["census/jones_upto16.csv", "census/jones_17.csv", "census/jones_17a.csv",
                 "census/jones_18a.csv", "census/jones_19a.csv"]:
        path = os.path.join(ROOT, path)
        if not os.path.exists(path):
            continue
        for name, g, text in csv.reader(open(path)):
            low, coefficients = text.split("|")
            values = [int(c) % P for c in coefficients.split()]
            first = next(k for k, v in enumerate(values) if v)
            last = max(k for k, v in enumerate(values) if v)
            if last - first > LARGEST:
                continue
            add_poly(found, int(low) + first, tuple(values[first:last + 1]))
    lists = sorted(glob.glob(ROOT + "/census/reduced_1[89]n_part0?.csv")) + sorted(glob.glob(ROOT + "/census/families_*.csv"))
    for path in lists:
        for prime, low, digits, name in csv.reader(open(path)):
            if int(prime) != P or len(digits) - 1 > LARGEST:
                continue
            add_poly(found, int(low), tuple(int(d) for d in digits))
    print(len(found), "polynomials before joins", flush=True)
    LIMIT = 45
    by_width = {}
    for poly in found:
        by_width.setdefault(len(poly[1]) - 1, set()).add(poly)

    def product(p, q):
        result = [0] * (len(p[1]) + len(q[1]) - 1)
        for i, x in enumerate(p[1]):
            if x:
                for j, y in enumerate(q[1]):
                    result[i + j] = (result[i + j] + x * y) % P
        return (p[0] + q[0], tuple(result))
    changed = True
    while changed:
        changed = False
        for w1 in sorted(by_width):
            for w2 in sorted(by_width):
                if w1 > w2 or w1 + w2 > LARGEST:
                    continue
                target = by_width.setdefault(w1 + w2, set())
                before = len(target)
                for p in list(by_width[w1]):
                    if p == (0, (1,)):
                        continue
                    for q in list(by_width[w2]):
                        new = product(p, q)
                        if -LIMIT <= new[0] and new[0] + w1 + w2 <= LIMIT:
                            target.add(new)
                changed = changed or len(target) != before
    found = set().union(*by_width.values())
    print(len(found), "polynomials after joins", flush=True)
    return found


if os.path.exists(saved):
    found = pickle.load(open(saved, "rb"))
else:
    found = build()
    pickle.dump(found, open(saved, "wb"))

F = [1, -2, 3, -4, 4, -4, 3, -2, 1]  # lowest power first


def remainder(low, values):
    """Remainder modulo f and 3 of t^low * values, as a tuple of 8 coefficients."""
    shift = low % 36  # t^36 = 1 modulo (3, f)
    poly = [0] * shift + [v % P for v in values]
    while len(poly) > 8:
        top = poly.pop()
        if top:
            for k in range(8):
                poly[len(poly) - 8 + k] = (poly[len(poly) - 8 + k] - top * F[k]) % P
    return tuple(poly + [0] * (8 - len(poly)))


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


h = mul(mul([-1, 0, 0, 1], [-1, 1]), [1, 0, 1])
h2 = mul(h, [-1, 2])
pad = lambda v: list(v) + [0] * (8 - len(v))
families = {"(i)": ([1], h), "(ii)": ([0, 1, 0, 1, -1], h2), "(iii)": ([0, 0, 1, 0, 1, -1, 1, -1], h),
            "(iv)": ([0, 2, -2, 3, -3, 2, -2, 1], h2)}
reference = {}
for label, (base, step) in families.items():
    for n in range(P):
        key = tuple((x + n * y) % P for x, y in zip(pad(base), pad(step)))
        reference.setdefault(key, []).append(f"{label} n={n}")
assert len(reference) == 10


def trimmed(a, coefficients):
    nonzero = [k for k, v in enumerate(coefficients) if v]
    return (a + nonzero[0], tuple(coefficients[nonzero[0]:nonzero[-1] + 1]))


with open(output, "w") as out:
    for w in range(7, LARGEST + 1):
        for a in range(-30, 14):
            missing = []
            total = 0
            for coefficients in itertools.product(range(P), repeat=w + 1):
                if not any(coefficients):
                    continue
                key = remainder(a, coefficients)
                if key not in reference:
                    continue
                total += 1
                poly = trimmed(a, list(coefficients))
                if poly not in found:
                    missing.append((" = ".join(reference[key]), poly))
            out.write(f"width {w} window {a} .. {a + w}: {total} allowed, {len(missing)} missing\n")
            for label, (low, values) in missing:
                out.write(f"    {label}: lowest power {low}, coefficients {''.join(map(str, values))}\n")
print("done")
