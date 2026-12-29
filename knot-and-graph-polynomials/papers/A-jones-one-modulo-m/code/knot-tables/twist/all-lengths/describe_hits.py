# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Describe the knots of the lines of row-all-lengths that are not marked exact.

    sage -python /work/twist/all-lengths/describe_hits.py HITS.csv

For each line `name,crossing,j,m,kind,exact` it draws the knot in both directions of the
row, keeps the direction whose Jones polynomial is what the line says, and prints the
Jones polynomial, the number of crossings before and after Regina's simplification and
the knot signature of the simplified diagram (to compare with knots we already have).
"""
import csv
import sys

sys.path.insert(0, "/work/pylib")
sys.path.insert(0, "/work")
import regina

from build_twisted import twisted_crossings, planar_diagram_code, jones_by_regina

rows = [r for r in csv.reader(open(sys.argv[1])) if len(r) == 6 and r[2] != "every"]
wanted = {r[0] for r in rows}
signatures = {}
for path in ("/work/twist/anchored/seeds_all_upto16.csv", "/work/census/seeds_17a.csv", "/work/twist/all-lengths/hit_seeds.csv"):
    for row in csv.reader(open(path)):
        if row[0] in wanted:
            signatures[row[0]] = row[1]
for name, crossing, j, m, kind, flag in rows:
    j, m = int(j), int(m)
    k = 0 if kind == "one" else int(kind.split(":")[1])
    for direction in (0, 1):
        code = planar_diagram_code(twisted_crossings(signatures[name], [(int(crossing), direction, 2 * j - 1)]))
        if code is None:
            continue
        link = regina.Link.fromPD(code)
        jones = jones_by_regina(link)
        if any((c - (1 if e == k else 0)) % m for e, c in jones.items()):
            continue
        before = link.size()
        link.intelligentSimplify()
        print(f"{name} crossing {crossing} row {2 * j - 1} direction {direction}, modulo {m}, {kind}:"
              f" {before} crossings drawn, {link.size()} after simplifying, signature {link.knotSig()}")
        print("    Jones polynomial:", sorted(jones.items()), flush=True)
