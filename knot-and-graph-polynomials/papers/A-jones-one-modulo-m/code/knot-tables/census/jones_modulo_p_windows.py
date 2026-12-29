# Paper A uses this for the counts of Jones polynomials modulo 2 and 3 (the section on counting). How to run it: see README.md of the paper folder.
"""Count Jones polynomials modulo a prime p in windows of powers of t.

    python3 -I -u census/jones_modulo_p_windows.py PRIME LARGEST_WIDTH [joins] [families]   (from knot-tables)

Aiello, Baader and Ferretti (arXiv 2204.12259, Theorem 1) prove that among the Laurent
polynomials modulo p with powers from a to b (b - a at least 7), at most the share 4/p^7
are Jones polynomials of knots. The window holds p^(b-a+1) polynomials, so the bound is
4 * p^(b-a-6). This script counts how many are found among the prime knots in
census/jones_upto16.csv, census/jones_17.csv and census/jones_17a.csv (those present) and their mirror images.
Joins of knots are formed only with the third argument "joins". A polynomial is stored as (lowest power, coefficients).
"""
import csv
import os
import sys
from collections import Counter

PRIME, LARGEST = int(sys.argv[1]), int(sys.argv[2])
found = set()
for path in ["census/jones_upto16.csv", "census/jones_17.csv", "census/jones_17a.csv", "census/jones_18a.csv", "census/jones_19a.csv"]:
    if not os.path.exists(path):
        continue
    for name, g, text in csv.reader(open(path)):
        low, coefficients = text.split("|")
        values = [int(c) % PRIME for c in coefficients.split()]
        first = next(k for k, v in enumerate(values) if v)
        last = max(k for k, v in enumerate(values) if v)
        if last - first > LARGEST:
            continue
        values = tuple(values[first:last + 1])
        low = int(low) + first
        found.add((low, values))
        found.add((-(low + len(values) - 1), values[::-1]))
# The knots with 18 and 19 crossings that are not alternating come as short lists written
# by census/reduce_polynomials.py: lines `prime,lowest power,digits,name`, one per
# different polynomial (modulo 2 up to width 20, modulo 3 up to width 12).
import glob
for path in sorted(glob.glob("census/reduced_1[89]n_part0?.csv")):
    for prime, low, digits, name in csv.reader(open(path)):
        if int(prime) != PRIME or len(digits) - 1 > LARGEST:
            continue
        values = tuple(int(d) for d in digits)
        low = int(low)
        found.add((low, values))
        found.add((-(low + len(values) - 1), values[::-1]))
print(len(found), "polynomials modulo", PRIME, "of width at most", LARGEST, "from the tables")
# With the argument "families" anywhere after the width, add the polynomials of knots that
# come from a table knot by replacing one crossing with a row of crossings. They were
# worked out by the formula of Proposition 6.6 (jones-scan/src/bin/row-families.rs) and
# are in census/families_*.csv in the same form as the short lists above.
if "families" in sys.argv[3:]:
    for path in sorted(glob.glob("census/families_*.csv")):
        for prime, low, digits, name in csv.reader(open(path)):
            if int(prime) != PRIME or len(digits) - 1 > LARGEST:
                continue
            values = tuple(int(d) for d in digits)
            low = int(low)
            found.add((low, values))
            found.add((-(low + len(values) - 1), values[::-1]))
print(len(found), "polynomials modulo", PRIME, "of width at most", LARGEST)
print("single terms found:", sorted((p[0], p[1][0]) for p in found if len(p[1]) == 1))
# With a third argument "joins", add the polynomials of joins of knots: the Jones
# polynomial of a join is the product. Modulo a prime the lowest and highest terms of a
# product never cancel, so widths add. Only powers between -45 and 45 are kept; without
# that limit the set would grow for ever, because products move further and further out.
if len(sys.argv) > 3 and sys.argv[3] == "joins":
    LIMIT = 45
    by_width = {}
    for poly in found:
        by_width.setdefault(len(poly[1]) - 1, set()).add(poly)
    def product(p, q):
        result = [0] * (len(p[1]) + len(q[1]) - 1)
        for i, x in enumerate(p[1]):
            if x:
                for j, y in enumerate(q[1]):
                    result[i + j] = (result[i + j] + x * y) % PRIME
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
    print(len(found), "polynomials after adding joins, powers between", -LIMIT, "and", LIMIT)
# Count per (lowest power, highest power), then add up over each window.
exact = Counter((p[0], p[0] + len(p[1]) - 1) for p in found)
for span in range(7, LARGEST + 1):
    bound = 4 * PRIME ** (span - 6)
    counts = []
    for a in range(-30, 14):
        b = a + span
        counts.append((a, sum(n for (low, high), n in exact.items() if low >= a and high <= b)))
    full = [a for a, n in counts if n == bound]
    over = [(a, n) for a, n in counts if n > bound]
    best = max(n for a, n in counts)
    print(f"width {span}: counts by a: {counts}")
    print(f"width {span}: bound {bound}; full for {len(full)} values of a"
          f"{' from ' + str(min(full)) + ' to ' + str(max(full)) if full else ''}; largest count {best}; above the bound: {over}")
