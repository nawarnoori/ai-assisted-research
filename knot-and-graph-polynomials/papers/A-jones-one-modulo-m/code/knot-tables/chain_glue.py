# census/check_representatives_with_regina.py uses this: it glues several knots in a chain, and it has the function jones_of. How to run the programs: see README.md of the paper folder.
"""Glue several knots in a chain so that the moduli of their Jones polynomials multiply.

    sage -python -u /work/chain_glue.py NAME NAME [NAME ...]

Each NAME is a knot in twist/chain_candidates.csv (name, knot signature, g), where g is the
number modulo which its Jones polynomial is 1. The first or the last NAME may instead be piece_modN,
a knot made from a braid, read from twist/pieces/piece_modN.json. The first and last knot need one crossing
whose change (upper and lower strand exchanged) gives the unknot. Every knot in between
needs two such crossings that also give the unknot when both are changed: one is used to
glue the knot in, and the other is still there for the next gluing.

One gluing step is the one of homfly_glue.py: remove the chosen crossing from both knots,
run the strands through both remaining tangles and through one new crossing. The script
tries the knot with and without mirroring and both kinds of new crossing, and keeps the
first result whose Jones polynomial is 1 modulo the product of the g so far. It prints
the final knot as a PD code with its Jones polynomial.
"""
import csv
import json
import math
import sys

sys.path.insert(0, "/work/pylib")
sys.path.insert(0, "/work")
import regina
import build_twisted
from homfly_glue import code_of, exchanged, mirror, glued, renumbered


def jones_of(code):
    return build_twisted.jones_by_regina(regina.Link.fromPD(code))


def g_of(jones):
    rest = dict(jones)
    rest[0] = rest.get(0, 0) - 1
    values = [v for v in rest.values() if v]
    return math.gcd(*values) if values else 0


def changed(code, indices):
    arcs = 2 * len(code)
    return [exchanged(c, arcs) if n in indices else c for n, c in enumerate(code)]


def is_trivial(code):
    return jones_of(code) == {0: 1}


def usable(code):
    """Crossings whose change gives Jones polynomial 1, and pairs of them that also give 1
    when both are changed."""
    single = [n for n in range(len(code)) if is_trivial(changed(code, {n}))]
    pairs = [(a, b) for a in single for b in single if a != b and is_trivial(changed(code, {a, b}))]
    return single, pairs


def main():
    table = {name: (signature, int(g)) for name, signature, g in csv.reader(open("/work/twist/chain_candidates.csv"))}
    names = sys.argv[1:]
    if names[0].startswith("piece_mod"):
        # A knot made from a braid by braid_pieces.py, which records its unknotting crossing.
        piece = json.load(open(f"/work/twist/pieces/{names[0]}.json"))
        code = [tuple(c) for c in renumbered([tuple(c) for c in piece["pd_code"]])]
        modulus, glue_at = piece["modulus"], piece["unknotting_crossing"]
    else:
        signature, modulus = table[names[0]]
        code = code_of(regina.Link.fromKnotSig(signature))
        single, _ = usable(code)
        glue_at = single[0]
    for position, name in enumerate(names[1:], start=1):
        if name.startswith("piece_mod"):
            # A braid knot has one known unknotting crossing, so it can only come last.
            piece = json.load(open(f"/work/twist/pieces/{name}.json"))
            knot = [tuple(c) for c in renumbered([tuple(c) for c in piece["pd_code"]])]
            g, single, pairs = piece["modulus"], [piece["unknotting_crossing"]], []
        else:
            signature, g = table[name]
            knot = code_of(regina.Link.fromKnotSig(signature))
            single, pairs = usable(knot)
        last = position == len(names) - 1
        if last:
            choices = [(c, None) for c in single]
        else:
            choices = pairs
        if not choices:
            sys.exit(f"{name} has no usable crossing{'' if last else ' pair'}")
        found = None
        for use, spare in choices:
            for mirrored in (False, True):
                other = mirror(knot, 2 * len(knot)) if mirrored else knot
                for exchange_new in (False, True):
                    new = renumbered(glued(code, glue_at, other, use, exchange_new))
                    if new is None or g_of(jones_of(new)) % (modulus * g):
                        continue
                    new = [tuple(c) for c in new]
                    if spare is None:
                        found = (new, None)
                    else:
                        index = len(code) - 1 + spare - (1 if spare > use else 0)
                        if is_trivial(changed(new, {index})):
                            found = (new, index)
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if not found:
            sys.exit(f"no gluing of {name} worked")
        code, glue_at = found
        modulus *= g
        print(f"after {name}: {len(code)} crossings, Jones polynomial is 1 modulo {modulus}", flush=True)
    jones = jones_of(code)
    link = regina.Link.fromPD(code)
    link.intelligentSimplify()
    print(f"CHAIN {' '.join(names)}: g = {g_of(jones)}, {len(code)} crossings drawn, {link.size()} after simplifying")
    print(f"   PD {[list(c) for c in code]}")
    print(f"   Jones {dict(sorted(jones.items()))}")


if __name__ == "__main__":
    main()
