# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Check lines written by row-all-lengths with Regina.

    sage -python /work/twist/all-lengths/check_hits.py HITS.csv HOW_MANY

Each line is `name,crossing,j,m,kind,exact`. The script takes HOW_MANY lines that are not
marked exact, spread evenly, and all exact lines with j below -1 or above 2 up to the same
number. For each it draws the knot (the table knot with the crossing replaced by a row of
2j - 1 crossings, in both directions; for j = every it uses j = 3) and computes the Jones
polynomial with Regina. A line passes if in one direction the polynomial is what the line
says: 1 modulo m, or t^k modulo m. For exact lines it also reports how many crossings are
left after Regina's simplification (0 means the unknot was recognised).
"""
import csv
import sys

sys.path.insert(0, "/work/pylib")
sys.path.insert(0, "/work")
import regina

from build_twisted import twisted_crossings, planar_diagram_code, jones_by_regina

rows = [r for r in csv.reader(open(sys.argv[1])) if len(r) == 6]
how_many = int(sys.argv[2])
plain = [r for r in rows if r[5] != "exact"]
exact = [r for r in rows if r[5] == "exact" and r[2] != "every" and not -1 <= int(r[2]) <= 2]
sample = plain[::max(1, len(plain) // how_many)][:how_many] + exact[::max(1, len(exact) // how_many)][:how_many]
wanted = {r[0] for r in sample}
signatures = {}
for path in ("/work/twist/anchored/seeds_all_upto16.csv", "/work/census/seeds_17a.csv", "/work/twist/all-lengths/hit_seeds.csv"):
    for row in csv.reader(open(path)):
        if row[0] in wanted:
            signatures[row[0]] = row[1]
passed = failed = 0
left = {}
for name, crossing, j, m, kind, flag in sample:
    j = 3 if j == "every" else int(j)
    m = int(m)
    k = 0 if kind == "one" else int(kind.split(":")[1])
    ok = False
    for direction in (0, 1):
        code = planar_diagram_code(twisted_crossings(signatures[name], [(int(crossing), direction, 2 * j - 1)]))
        if code is None:
            continue
        link = regina.Link.fromPD(code)
        jones = jones_by_regina(link)
        rest = {e: c for e, c in jones.items() if (c - (1 if e == k else 0)) % m}
        if not rest:
            ok = True
            if flag == "exact":
                link.intelligentSimplify()
                left[link.size()] = left.get(link.size(), 0) + 1
                if jones != {0: 1}:
                    print("NOT EXACT:", name, crossing, j, flush=True)
    passed += ok
    failed += not ok
    if not ok:
        print("FAILS:", name, crossing, j, m, kind, flag, flush=True)
print(f"{len(rows)} lines, {passed + failed} checked, {passed} passed, {failed} failed;"
      f" exact lines by crossings left after simplifying: {sorted(left.items())}")
