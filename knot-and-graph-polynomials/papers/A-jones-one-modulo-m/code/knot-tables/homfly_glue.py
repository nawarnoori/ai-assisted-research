# Paper A uses this for a module that verify.py imports for the HOMFLY-PT gluing rule. How to run it: see README.md of the paper folder.
"""Glue two knots at crossings that unknot them, and test the HOMFLY-PT polynomial.

    sage -python -u /work/homfly_glue.py FIRST SECOND LIMIT_FIRST LIMIT_SECOND

FIRST and SECOND are moduli. The script reads homfly/recorded.csv for knots whose
HOMFLY-PT polynomial is 1 modulo FIRST, and modulo SECOND. In each drawing it looks for a
crossing whose change (upper and lower strand exchanged) gives the unknot.

For two such knots K1 and K2 it builds a knot G: remove the chosen crossing from both,
let the two strands that came out of the tangle of K1 run through the tangle of K2, then
through one new crossing, and back into the tangle of K1. The claim tested is that the
HOMFLY-PT polynomial of G is 1 modulo FIRST * SECOND when the new crossing is of the right
kind. The script tries both kinds and K2 with and without mirroring, and prints g, the
largest number dividing every coefficient of (HOMFLY-PT polynomial of G - 1).
"""
import csv
import math
import sys

sys.path.insert(0, "/work/pylib")
sys.path.insert(0, "/work")
import regina
from homfly_recorded import coefficients


def code_of(link):
    return [tuple(int(x) for x in crossing) for crossing in link.pdData()]


def over_runs_forward(crossing, arcs):
    """True if the upper strand runs from position 1 to position 3 of the crossing."""
    i, j, k, l = crossing
    return l == j % arcs + 1


def ends(crossing, arcs):
    """(in 1, in 2, out 1, out 2): the arcs of a crossing anticlockwise, the two arriving
    arcs first."""
    i, j, k, l = crossing
    return (i, j, k, l) if over_runs_forward(crossing, arcs) else (l, i, j, k)


def exchanged(crossing, arcs):
    """The same crossing with upper and lower strand exchanged."""
    i, j, k, l = crossing
    return (j, k, l, i) if over_runs_forward(crossing, arcs) else (l, i, j, k)


def mirror(code, arcs):
    return [exchanged(crossing, arcs) for crossing in code]


def unknotting_crossings(code):
    arcs = 2 * len(code)
    found = []
    for index in range(len(code)):
        changed = [exchanged(c, arcs) if n == index else c for n, c in enumerate(code)]
        link = regina.Link.fromPD(changed)
        if str(link.jones()) == "1":
            link.intelligentSimplify()
            if link.size() == 0:
                found.append(index)
    return found


def glued(code_x, index_x, code_y, index_y, exchange_new):
    arcs_x, arcs_y = 2 * len(code_x), 2 * len(code_y)
    in1, in2, out1, out2 = ends(code_x[index_x], arcs_x)
    shift = arcs_x + 2
    y = [tuple(arc + shift for arc in crossing) for crossing in code_y]
    y_in1, y_in2, p, q = ends(tuple(arc - shift for arc in y[index_y]), arcs_y)
    p, q = p + shift, q + shift
    new = y[index_y]
    if exchange_new:
        new = tuple(arc + shift for arc in exchanged(tuple(arc - shift for arc in new), arcs_y))
    # The new crossing keeps the arriving arcs of the removed crossing of K2. Its two
    # leaving arcs go to the arcs that left the removed crossing of K1.
    new = tuple({p: out1, q: out2}.get(arc, arc) for arc in new)
    result = [crossing for n, crossing in enumerate(code_x) if n != index_x]
    for n, crossing in enumerate(y):
        if n != index_y:
            # The far ends of the two cut arcs take the strands arriving from K1.
            result.append(tuple({p: in2, q: in1}.get(arc, arc) for arc in crossing))
    result.append(new)
    return result


def renumbered(crossings):
    """Number the arcs 1, 2, 3, ... along the knot. Returns None if it is not one loop."""
    import build_twisted
    return build_twisted.planar_diagram_code(crossings)


def homfly_g(link):
    poly = coefficients(str(link.homflyAZ()))
    poly[(0, 0)] = poly.get((0, 0), 0) - 1
    values = [v for v in poly.values() if v]
    return math.gcd(*values) if values else 0


def candidates(modulus, limit):
    found = []
    for name, signature, g_jones, g_homfly in csv.reader(open("/work/homfly/recorded.csv")):
        if int(g_homfly) % modulus or int(g_homfly) == 0:
            continue
        code = code_of(regina.Link.fromKnotSig(signature))
        for index in unknotting_crossings(code):
            found.append((name, code, index))
            break
        if len(found) >= limit:
            break
    return found


def main():
    first_modulus, second_modulus = int(sys.argv[1]), int(sys.argv[2])
    first = candidates(first_modulus, int(sys.argv[3]))
    print(f"modulo {first_modulus}: knots with an unknotting crossing: {[(n, i) for n, _, i in first]}", flush=True)
    second = candidates(second_modulus, int(sys.argv[4]))
    print(f"modulo {second_modulus}: knots with an unknotting crossing: {[(n, i) for n, _, i in second]}", flush=True)
    for name_x, code_x, index_x in first:
        for name_y, code_y, index_y in second:
            for mirrored in (False, True):
                code = mirror(code_y, 2 * len(code_y)) if mirrored else code_y
                for exchange_new in (False, True):
                    crossings = renumbered(glued(code_x, index_x, code, index_y, exchange_new))
                    if crossings is None:
                        print(f"{name_x} with {name_y}, mirrored {mirrored}, new crossing exchanged {exchange_new}: not one loop")
                        continue
                    link = regina.Link.fromPD(crossings)
                    g = homfly_g(link)
                    jones = str(link.jones())
                    link.intelligentSimplify()
                    print(f"{name_x} with {name_y}, mirrored {mirrored}, new crossing exchanged {exchange_new}: "
                          f"g for HOMFLY-PT = {g}; {len(crossings)} crossings drawn, {link.size()} after simplifying", flush=True)
                    if g and g % (first_modulus * second_modulus) == 0:
                        print(f"   FOUND PD {[list(c) for c in crossings]}")
                        print(f"   Jones {jones}")
                        print(f"   knot signature {link.knotSig()}", flush=True)


if __name__ == "__main__":
    main()
