# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Write explicit mutations between the knots for 5 that have the same HOMFLY-PT polynomial and the same volume.

A mutation takes a circle that meets a drawing in four points and turns the tangle inside it by half a turn. The search is that
of referee U (functions cuts, part and diagrams of U_4_mutants.py); this script stores for each pair of knots one drawing,
the four arcs, the crossings inside and the kind of turn. paper-A/verify.py checks the stored mutations with its own code.
Run from the project folder with a Python that has SnapPy 3.3.2 and Regina 7.4.1:
    PYTHON knot-tables/tangle-all/find_mutations.py > check-outputs/mutations_of_knots_for_5_2026-12-25.json
"""
import csv
import json
import sys

sys.path[:0] = ["check-outputs/settle-2026-12-24"]
from U_common import link_of, pd_of
from U_4_mutants import cuts, part, diagrams, signature

drawings = {}
for row in csv.reader(open("knot-tables/tangle-all/new_knots_all_tangles.csv")):
    if not row[0].startswith("#"):
        drawings[row[3].split(":")[0]] = row[2]
for row in csv.reader(open("knot-tables/twist/all-lengths/new_knots_registry.csv")):
    drawings[row[2].split(":")[0]] = row[5]
GROUPS = [["19nh_051346842", "19nh_051346843", "19nh_176272521", "19nh_056317369"], ["19nh_025021060", "18nh_00720820"],
          ["18nh_09893293", "19nh_018500584"]]
TURNS = ("half turn in the plane", "half turn about the axis between a,b and c,d", "half turn about the axis between a,d and b,c")


def turned(pd, inside, cut, kind):
    a, b, c, d = cut
    move = ({a: c, c: a, b: d, d: b}, {a: b, b: a, c: d, d: c}, {a: d, d: a, b: c, c: b})[kind]
    out = []
    for i, x in enumerate(pd):
        if i in inside:
            x = tuple(move.get(z, z) for z in x)
            if kind:
                x = (x[1], x[0], x[3], x[2])
        out.append(x)
    return out


found = []
for group in GROUPS:
    names = {signature(pd_of(link_of(drawings[seed]))): seed for seed in group}
    assert len(names) == len(group)
    missing = {(x, y) for i, x in enumerate(group) for y in group[i + 1:]}
    for start in group:
        for drawing in sorted(diagrams(drawings[start], 30)):
            pd = pd_of(link_of(drawing))
            for cut in sorted(cuts(pd)):
                inside = part(pd, cut)
                if inside is None or len(inside) < 2 or len(pd) - len(inside) < 2:
                    continue
                for kind in range(3):
                    end = names.get(signature(turned(pd, inside, cut, kind)))
                    pair = next((p for p in missing if set(p) == {start, end}), None)
                    if pair:
                        missing.discard(pair)
                        found.append({"from": start, "to": end, "drawing": [list(x) for x in pd], "arcs": list(cut),
                                      "inside": sorted(inside), "turn": kind, "what": TURNS[kind]})
                        print(start, "->", end, len(pd), "crossings,", len(inside), "inside,", TURNS[kind], file=sys.stderr, flush=True)
    print("pairs without a single mutation found:", sorted(missing), file=sys.stderr, flush=True)
json.dump(found, sys.stdout, indent=0)
