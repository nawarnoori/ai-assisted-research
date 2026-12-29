# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Own check of the claim that three all-lengths drawings are knots different from the
table knots that have the same Jones polynomial.

    sage -python /work/twist/all-lengths/twin_check.py        (SageMath image, from knot-tables)

For each case it draws the table knot SEED with crossing C replaced by a row of three
crossings (j = -1, both directions), keeps the direction whose Jones polynomial is 1
modulo 5, and compares with the table knot TWIN: Jones polynomial, HOMFLY-PT polynomial
(also against the mirror image of the twin) and the volume from the SnapPea kernel.
"""
import csv, sys
sys.path.insert(0, "/work/pylib"); sys.path.insert(0, "/work")
import regina
from build_twisted import twisted_crossings, planar_diagram_code, jones_by_regina

signatures = {}
for path in ("/work/twist/all-lengths/hit_seeds.csv", "/work/census/seeds_17n.csv"):
    for row in csv.reader(open(path)):
        signatures.setdefault(row[0], row[1])
def volume(link):
    t = regina.SnapPeaTriangulation(link.complement())
    return round(t.volume(), 5), str(t.solutionType())
def mirror(link):
    m = regina.Link(link); m.reflect(); return m
CASES = [("19nh_001368943", 2, "17nh_1956596"), ("19nh_014558225", 11, "19nh_089725130"), ("18nh_10765893", 12, "19nh_093843735")]
for seed, crossing, twin in CASES:
    twin_link = regina.Link.fromKnotSig(signatures[twin])
    for direction in (0, 1):
        code = planar_diagram_code(twisted_crossings(signatures[seed], [(crossing, direction, -3)]))
        if code is None:
            continue
        link = regina.Link.fromPD(code)
        jones = {e: c for e, c in jones_by_regina(link).items() if c}
        minus = dict(jones); minus[0] = minus.get(0, 0) - 1
        if any(c % 5 for c in minus.values()):
            continue
        link.intelligentSimplify()
        twin_jones = {e: c for e, c in jones_by_regina(twin_link).items() if c}
        same_jones = jones == twin_jones or jones == {-e: c for e, c in twin_jones.items()}
        h = link.homflyAZ()
        same_homfly = h == twin_link.homflyAZ() or h == mirror(twin_link).homflyAZ()
        print(seed, "crossing", crossing, "direction", direction, ":", link.size(), "crossings, signature", link.knotSig())
        print("   same Jones polynomial as", twin, "(allowing mirror):", same_jones)
        print("   same HOMFLY-PT polynomial as", twin, "or its mirror image:", same_homfly)
        print("   volume", volume(link), " twin volume", volume(twin_link), flush=True)
