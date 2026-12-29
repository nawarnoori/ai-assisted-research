# Paper A uses this for test (e), plats. How to run it: see README.md of the paper folder.
# Independent check of the two knots that the all-tangles program reports as new knots for 5.
# For each knot signature: Jones polynomial from Regina, test modulo 5, compare with all registry knots.
import sys
sys.path.insert(0, "/work/pylib")
import regina
sigs = {
 "from 18nh_04968141": "wabcdefgchijkilmndgopfeqrsatqnhuvboptrmljkuvsxrDwLk1adeoJ3-Nd",
 "from 18nh_00720820": "xabcdefghijkaflmnopqrdcpstqrtsouvbenmlwjkvuwghiBnvzvsReV-X--eop",
}
def coeffs(link):
    j = link.jones()               # Laurent polynomial in sqrt(t)
    lo, hi = j.minExp(), j.maxExp()
    return lo, [int(str(j[e])) for e in range(lo, hi + 1, 2)]
known = set()
for line in open("/work/twist/all-lengths/new_knots_registry.csv"):
    f = line.split(",")
    for sig in (f[3], f[5]):
        try:
            k = regina.Link.fromKnotSig(sig)
            known.add(k.homfly().str()); m = regina.Link(k); m.reflect(); known.add(m.homfly().str())
        except Exception:
            pass
for name, sig in sigs.items():
    k = regina.Link.fromKnotSig(sig)
    lo, c = coeffs(k)
    v_minus_1 = list(c)
    if lo <= 0 <= lo + 2 * (len(c) - 1):
        v_minus_1[(0 - lo) // 2] -= 1
    m = regina.Link(k); m.reflect()
    print(name, "| crossings", k.size(), "| components", k.countComponents(),
          "| lowest power of t", lo / 2, "| coefficients", c)
    print("   every coefficient of V - 1 divisible by 5:", all(x % 5 == 0 for x in v_minus_1),
          "| V is 1:", c == [1] and lo == 0, "| determinant", abs(sum(x * (-1) ** i for i, x in enumerate(c))),
          "| HOMFLY-PT equal to a registry knot or its mirror image:", k.homfly().str() in known or m.homfly().str() in known)
    s = regina.Link(k); s.intelligentSimplify()
    print("   crossings after Regina's simplification:", s.size(), "| volume", round(regina.SnapPeaTriangulation(k.complement()).volume(), 5))
