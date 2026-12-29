# Paper A uses this for a module that verify.py imports; it draws the diagrams of the knots found by twisting. How to run it: see README.md of the paper folder.
"""Build the explicit diagram of a knot found by the twist search and confirm its Jones
polynomial with two independent programs.

    sage -python /work/build_twisted.py RECORDS.csv [RECORDS.csv ...]

Each line of a records file is a line written by twist-search:
    name,knot_sig,CROSSING:DIRECTION:N ...,total crossings,kind,g,lowest power|coefficients

The twist search never draws the twisted knot. It gets the Jones polynomial from a formula.
This script draws it: it replaces each chosen crossing by a row of N crossings and writes
the result as a planar diagram code (PD code). Regina then computes the Jones polynomial
from that code with its own method, and SageMath does the same again. Neither uses the
formula or any code of the twist search, so agreement confirms both the formula and the
knot. The script also prints the HOMFLY-PT polynomial reduced modulo g, and the number of
crossings that is left after Regina simplifies the diagram.

For each distinct Jones polynomial in the input only the line with the fewest crossings is
checked, unless the environment variable ALL_LINES is set.
"""
import csv
import os
import sys

sys.path.insert(0, "/work/pylib")
sys.path.insert(0, "/work")
import regina
from sage.all import Link, LaurentPolynomialRing, ZZ

import twist_family


def row(crossing, n, direction, new_arcs):
    """Return the crossings of a row of |n| crossings that replaces `crossing`.

    `crossing` is (a, b, c, d): its four arcs anticlockwise, starting at one end of the
    lower strand. Every crossing returned has the same form. In direction 0 the row runs
    from the arcs a, b to the arcs d, c. In direction 1 it runs from a, d to b, c. A
    positive n repeats the crossing as it is; a negative n uses crossings with upper and
    lower strand exchanged. `new_arcs` hands out unused arc numbers.
    """
    a, b, c, d = crossing
    count = abs(n)
    result = []
    if direction == 0:
        # e continues the side of a and d, f continues the side of b and c.
        e = [a] + [next(new_arcs) for _ in range(count - 1)] + [d]
        f = [b] + [next(new_arcs) for _ in range(count - 1)] + [c]
        for i in range(1, count + 1):
            if n > 0:
                result.append((e[i - 1], f[i - 1], f[i], e[i]))
            else:
                result.append((f[i - 1], f[i], e[i], e[i - 1]))
    else:
        # g continues the side of a and b, h continues the side of d and c.
        g = [a] + [next(new_arcs) for _ in range(count - 1)] + [b]
        h = [d] + [next(new_arcs) for _ in range(count - 1)] + [c]
        for i in range(1, count + 1):
            if n > 0:
                result.append((g[i - 1], g[i], h[i], h[i - 1]))
            else:
                result.append((g[i], h[i], h[i - 1], g[i - 1]))
    return result


def twisted_crossings(signature, rows):
    """Crossings of the knot `signature` after replacing crossings as `rows` says.
    `rows` is a list of (crossing index, direction, n)."""
    crossings, _ = twist_family.decode(signature)

    def numbers(start):
        while True:
            yield start
            start += 1

    new_arcs = numbers(2 * len(crossings))
    chosen = {index: (direction, n) for index, direction, n in rows}
    result = []
    for index, crossing in enumerate(crossings):
        if index in chosen:
            direction, n = chosen[index]
            result.extend(row(crossing, n, direction, new_arcs))
        else:
            result.append(crossing)
    return result


def planar_diagram_code(crossings):
    """Turn crossings given without a direction of travel into a PD code.

    Walks once along the knot, going straight over or under at each crossing, and numbers
    the arcs 1, 2, 3, ... in the order met. Each crossing is then written starting with the
    arc on which the walk arrives on the lower strand, anticlockwise. Returns None if the
    walk does not pass along every arc, which means the diagram is not a single knot.
    """
    places = {}
    for index, crossing in enumerate(crossings):
        for position, arc in enumerate(crossing):
            places.setdefault(arc, []).append((index, position))
    if any(len(found) != 2 for found in places.values()):
        return None
    number = {}
    arrives_lower = {}
    index, position = 0, 2          # Leave crossing 0 along its lower strand.
    for step in range(1, 2 * len(crossings) + 1):
        arc = crossings[index][position]
        if arc in number:
            return None
        number[arc] = step
        first, second = places[arc]
        index, position = second if first == (index, position) else first
        if position % 2 == 0:
            arrives_lower[index] = position
        position = (position + 2) % 4
    if len(number) != 2 * len(crossings) or len(arrives_lower) != len(crossings):
        return None
    code = []
    for index, crossing in enumerate(crossings):
        start = arrives_lower[index]
        code.append([number[crossing[(start + k) % 4]] for k in range(4)])
    return code


def jones_by_regina(link):
    poly = link.jones()
    return {e // 2: int(str(poly[e])) for e in range(poly.minExp(), poly.maxExp() + 1) if int(str(poly[e]))}


def jones_by_sage(code):
    ring = LaurentPolynomialRing(ZZ, "t")
    poly = ring(Link(code).jones_polynomial())
    return {int(e): int(c) for e, c in poly.dict().items()}


def mirrored(jones):
    return {-e: c for e, c in jones.items()}


def main():
    csv.field_size_limit(10 ** 7)
    lines = {}
    for path in sys.argv[1:]:
        for record in csv.reader(open(path)):
            name, signature, rows, crossings, kind, g, text = record
            coefficients = tuple(text.split("|")[1].split())
            key = (kind, g, min(coefficients, coefficients[::-1]))
            if os.environ.get("ALL_LINES"):
                key = tuple(record)
            if key not in lines or int(crossings) < int(lines[key][3]):
                lines[key] = record
    failures = 0
    for record in sorted(lines.values(), key=lambda r: (int(r[3]), r[0], r[2])):
        name, signature, rows, crossings, kind, g, text = record
        g = int(g)
        low, coefficients = text.split("|")
        expected = {int(low) + i: int(c) for i, c in enumerate(coefficients.split()) if int(c)}
        chosen = [tuple(int(x) for x in part.split(":")) for part in rows.split()]
        code = planar_diagram_code(twisted_crossings(signature, chosen))
        print(f"=== {name} twisted at {rows}: {crossings} crossings, {kind}, g = {g}")
        if code is None:
            print("    FAILED: the diagram built is not a single knot")
            failures += 1
            continue
        link = regina.Link.fromPD(code)
        by_regina = jones_by_regina(link)
        by_sage = jones_by_sage(code)
        ok_regina = by_regina in (expected, mirrored(expected))
        ok_sage = by_sage in (expected, mirrored(expected))
        print("    PD code:", code)
        print("    components:", link.countComponents(), " crossings in the diagram:", link.size())
        print("    Jones polynomial from the twist search:", sorted(expected.items()))
        print("    Regina agrees:", ok_regina, "  SageMath agrees:", ok_sage)
        if not (ok_regina and ok_sage):
            print("    Regina:  ", sorted(by_regina.items()))
            print("    SageMath:", sorted(by_sage.items()))
            failures += 1
        # HOMFLY-PT, reduced modulo g. It is "1 modulo g" exactly when nothing is left
        # after subtracting 1 and dropping the coefficients that g divides.
        homfly = Link(code).homfly_polynomial()
        left = {powers: int(c) % g for powers, c in (homfly - 1).dict().items() if int(c) % g}
        print(f"    HOMFLY-PT is 1 modulo {g}:", not left, f"({len(left)} coefficients are not divisible)")
        simpler = regina.Link(link)
        simpler.intelligentSimplify()
        print("    crossings after Regina's simplification:", simpler.size(), " knot signature:", simpler.knotSig())
    print("lines checked:", len(lines), " failures:", failures)


if __name__ == "__main__":
    main()
