# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""python3 cable_check.py DUMP   Lemma 2.11 of arXiv 2404.03463v3 says that the extreme bracket coefficient of a drawing D and of
its n-fold parallel have the same size.  This compares both for n = 2 on all table drawings with at most 11 crossings."""
import sys, collections
from diagram import analyse
def double(pd):
    n = 2 * len(pd); out = []
    for i, (a, b, c, d) in enumerate(pd):
        right = (b == d % n + 1)                       # over strand runs d -> b (left to right); a is below, c above
        k = (lambda y: 1 - y) if right else (lambda y: y)
        for x in (0, 1):
            for y in (0, 1):
                low = (a, x) if y == 0 else ("v", i, x); top = (c, x) if y == 1 else ("v", i, x)
                lef = (d, k(y)) if x == 0 else ("h", i, y); rig = (b, k(y)) if x == 1 else ("h", i, y)
                out.append((low, rig, top, lef))
    return out
T = collections.Counter(); first = {}
for line in open(sys.argv[1]):
    name, c, w, pd, V = line.split("|")
    if int(c) > 11: continue
    pd = [tuple(map(int, x.split(","))) for x in pd.split(";")]
    R, Q = analyse(pd, [0] * len(pd)), analyse(double(pd), [0] * 4 * len(pd))
    for s, n in (("a", "nA"), ("b", "nB")):
        key = ("loops on this side" if R[n] else "no loops", "D:", abs(R[s]), "double of D:", abs(Q[s])); T[key] += 1; first.setdefault(key, name)
for k in sorted(T, key=str): print(*k, "| sides:", T[k], "| first:", first[k])
