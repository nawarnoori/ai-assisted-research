# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Decide whether the knots of exact lines of row-all-lengths are the unknot.

    sage -python /work/twist/all-lengths/unknot_check.py HITS.csv

Each line `name,crossing,j,m,kind,exact` claims Jones polynomial exactly 1. For each the
script draws the knot in the direction where Regina also finds Jones polynomial 1, then
asks whether it is the unknot: first by simplifying the diagram to no crossings, and if
that does not get there, by Regina's test on the complement of the knot
(`isSolidTorus`), which is a proof either way.
"""
import csv
import sys

sys.path.insert(0, "/work/pylib")
sys.path.insert(0, "/work")
import regina

from build_twisted import twisted_crossings, planar_diagram_code, jones_by_regina

rows = [r for r in csv.reader(open(sys.argv[1])) if len(r) == 6]
wanted = {r[0] for r in rows}
signatures = {row[0]: row[1] for row in csv.reader(open("/work/twist/anchored/seeds_all_upto16.csv")) if row[0] in wanted}
by_simplifying = by_complement = knotted = unclear = 0
for name, crossing, j, m, kind, flag in rows:
    done = False
    for direction in (0, 1):
        code = planar_diagram_code(twisted_crossings(signatures[name], [(int(crossing), direction, 2 * int(j) - 1)]))
        if code is None:
            continue
        link = regina.Link.fromPD(code)
        if jones_by_regina(link) != {0: 1}:
            continue
        done = True
        link.intelligentSimplify()
        if link.size() == 0:
            by_simplifying += 1
        elif link.complement().isSolidTorus():
            by_complement += 1
        else:
            knotted += 1
            print("KNOTTED WITH JONES POLYNOMIAL 1:", name, crossing, j, link.knotSig(), flush=True)
        break
    unclear += not done
print(f"{len(rows)} lines: unknot by simplifying {by_simplifying}, unknot by the complement test {by_complement},"
      f" knotted {knotted}, no direction gave Jones polynomial 1: {unclear}")
