# Paper A uses this for the counts of Jones polynomials modulo 2 and 3 (the section on counting). How to run it: see README.md of the paper folder.
"""Count Jones polynomials modulo 2 in every window of powers of t.

    python3 -I census/jones_modulo_2_windows.py LARGEST_WIDTH [prime]   (from knot-tables)

Question 2 of Aiello, Baader and Ferretti (arXiv 2204.12259): they prove that the window
of powers from a to b, with b - a at least 7, contains at most 2^(b-a-4) Jones polynomials
of knots modulo 2, and ask whether every window contains that many.

This script reads census/jones_upto16.csv (name, g, lowest power|coefficients for every
prime knot up to 16 crossings, written by sig-jones), reduces each polynomial modulo 2,
adds the mirror images (t replaced by 1/t), and then adds products, because the Jones
polynomial of a join of two knots is the product of their polynomials. Modulo 2 the
lowest and highest terms of a product never cancel, so the width of a product is the sum
of the widths. Only polynomials of width at most LARGEST_WIDTH are kept.

For every window from a to b it prints how many polynomials found lie inside it and the
bound 2^(b-a-4). A polynomial is stored as (lowest power, bits), bit k standing for the
power lowest + k.
"""
import csv
import sys

LARGEST = int(sys.argv[1])
found = set()
for name, g, text in csv.reader(open("census/jones_upto16.csv")):
    low, coefficients = text.split("|")
    low = int(low)
    bits = [int(c) % 2 for c in coefficients.split()]
    first = bits.index(1)
    last = len(bits) - 1 - bits[::-1].index(1)
    bits = bits[first:last + 1]
    low += first
    if len(bits) - 1 > LARGEST:
        continue
    mask = sum(b << k for k, b in enumerate(bits))
    found.add((low, mask))
    # The mirror image: powers negated.
    high = low + len(bits) - 1
    found.add((-high, sum(b << k for k, b in enumerate(reversed(bits)))))
print(len(found), "polynomials modulo 2 of width at most", LARGEST, "from prime knots and their mirror images")

def width(poly):
    return poly[1].bit_length() - 1

def product(p, q):
    result, a, shift = 0, p[1], 0
    while a:
        if a & 1:
            result ^= q[1] << shift
        a >>= 1
        shift += 1
    return (p[0] + q[0], result)

# Close under products, by total width. The polynomial 1 is left out as a factor.
by_width = {}
for poly in found:
    by_width.setdefault(width(poly), set()).add(poly)
# The second argument "prime" skips the products, which take very long in Python.
changed = len(sys.argv) < 3 or sys.argv[2] != "prime"
while changed:
    changed = False
    widths = sorted(by_width)
    for w1 in widths:
        for w2 in widths:
            if w1 > w2 or w1 + w2 > LARGEST or (w1 == 0 and w2 == 0):
                continue
            target = by_width.setdefault(w1 + w2, set())
            before = len(target)
            for p in list(by_width[w1]):
                if p == (0, 1):
                    continue
                for q in list(by_width[w2]):
                    target.add(product(p, q))
            if len(target) != before:
                changed = True
everything = set().union(*by_width.values())
print(len(everything), "polynomials after adding products")
print("single powers of t found:", sorted(p[0] for p in by_width.get(0, ())))

lowest = min(p[0] for p in everything)
highest = max(p[0] + width(p) for p in everything)
print("powers range from", lowest, "to", highest)
for span in range(7, LARGEST + 1):
    full, short = [], []
    for a in range(-30, 14):
        b = a + span
        count = sum(1 for p in everything if p[0] >= a and p[0] + width(p) <= b)
        (full if count == 2 ** (span - 4) else short).append((a, count))
    print(f"windows of b - a = {span}: bound {2 ** (span - 4)}; full for a in {[a for a, _ in full]}; "
          f"not full: {short}")
