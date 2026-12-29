# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Ask SnapPea again for the volume of knots whose first triangulation it called
"nongeometric" (a solution with some flat or negatively oriented tetrahedra).

    sage -python /work/twist/all-lengths/volume_second_opinion.py SIGNATURE [...]   (SageMath image)

For each knot it retriangulates the complement at random up to 40 times and prints the
solution type and volume each time the type or the number of tetrahedra changes. A
"geometric" solution certifies, up to rounding, that the knot is hyperbolic with that volume.
"""
import sys
sys.path.insert(0, "/work/pylib")
import regina
for signature in sys.argv[1:]:
    link = regina.Link.fromKnotSig(signature)
    t = regina.SnapPeaTriangulation(link.complement())
    seen = set()
    for attempt in range(40):
        key = (str(t.solutionType()), t.size())
        if key not in seen:
            seen.add(key)
            print(signature[:24], "attempt", attempt, "tetrahedra", t.size(), key[0], "volume %.6f" % t.volume(), flush=True)
        if "Geometric" in key[0] and "Non" not in key[0]:
            break
        t.randomize()
