# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Sort every hit of the all-lengths test into knots, telling knots apart by the HOMFLY-PT
polynomial (up to mirror image) and not only by the Jones polynomial.

    sage -python /work/twist/all-lengths/classify_hits.py HITS.csv [HITS2.csv ...]   (SageMath image)

Each hit line is `name,crossing,j,m,kind,exact`. The knot is the table knot `name` with
that crossing replaced by a row of 2j - 1 crossings; of the two directions the one whose
Jones polynomial is 1 modulo m is kept. For each different HOMFLY-PT polynomial the
script prints one representative with its Jones polynomial, crossings after simplifying,
volume, the hit lines that gave it, and which of the four table knots for 5 it is, if any.
Seed signatures come from twist/all-lengths/hit_seeds.csv.
"""
import csv, sys
sys.path.insert(0, "/work/pylib"); sys.path.insert(0, "/work")
import regina
from build_twisted import twisted_crossings, planar_diagram_code, jones_by_regina

signatures = {row[0]: row[1] for row in csv.reader(open("/work/twist/all-lengths/hit_seeds.csv"))}
TABLE = ["17nh_1956596", "19nh_093843735", "19nh_089725130", "19nh_026709103"]
def mirror(link):
    m = regina.Link(link); m.reflect(); return m
def key(link):
    a, b = str(link.homflyAZ()), str(mirror(link).homflyAZ())
    return min(a, b)
table_keys = {key(regina.Link.fromKnotSig(signatures[name])): name for name in TABLE}
groups = {}
seen = set()
for path in sys.argv[1:]:
    for row in csv.reader(open(path)):
        name, crossing, j, m = row[0], int(row[1]), row[2], int(row[3])
        if (name, crossing, j, m) in seen or j == "every":
            continue
        seen.add((name, crossing, j, m))
        for direction in (0, 1):
            code = planar_diagram_code(twisted_crossings(signatures[name], [(crossing, direction, 2 * int(j) - 1)]))
            if code is None:
                continue
            link = regina.Link.fromPD(code)
            jones = {e: c for e, c in jones_by_regina(link).items() if c}
            minus = dict(jones); minus[0] = minus.get(0, 0) - 1
            if any(c % m for c in minus.values()) or not any(minus.values()):
                continue
            link.intelligentSimplify()
            group = groups.setdefault(key(link), {"lines": [], "best": None, "jones": sorted(jones.items())})
            group["lines"].append("%s:%d:%s:%d" % (name, crossing, j, direction))
            if group["best"] is None or link.size() < group["best"].size():
                group["best"] = regina.Link(link)
print(len(seen), "hit lines,", len(groups), "different knots (by HOMFLY-PT polynomial up to mirror image)")
for k, group in sorted(groups.items(), key=lambda item: item[1]["best"].size()):
    best = group["best"]
    t = regina.SnapPeaTriangulation(best.complement())
    print()
    print("table knot " + table_keys[k] if k in table_keys else "NOT A TABLE KNOT FOR 5", "; smallest drawing", best.size(), "crossings; volume %.5f (%s)" % (t.volume(), t.solutionType()))
    print("   signature", best.knotSig())
    # Every power from the lowest to the highest is printed, zeros included; an earlier
    # version left the zeros out, which shifted the coefficients after a gap.
    by_power = dict(group["jones"])
    print("   Jones", [by_power.get(e, 0) for e in range(min(by_power), max(by_power) + 1)], "lowest power", min(by_power))
    print("   from", len(group["lines"]), "lines:", " ".join(group["lines"][:12]), flush=True)
