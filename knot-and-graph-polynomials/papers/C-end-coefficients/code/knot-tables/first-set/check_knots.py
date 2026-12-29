# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""python3 check_knots.py DUMP...   Tests the conjecture and each proof step on the table knots."""
import sys, collections
from diagram import *
N = collections.Counter(); big = collections.defaultdict(int); small = collections.defaultdict(int); bad = collections.Counter(); ex = {}
gen = collections.Counter(); conv = None; nb = 0
for f in sys.argv[1:]:
    for line in open(f):
        name, c, w, pd, V = line.rstrip("\n").split("|"); c, w = int(c), int(w)
        pd = [tuple(map(int, x.split(","))) for x in pd.split(";")]
        V = {int(x.split(":")[0]): int(x.split(":")[1]) for x in V.split()}
        lo, hi = min(V), max(V); d = c - (hi - lo) // 2; kind = "a" if "a" in name else "n"
        e = sorted((abs(V[lo]), abs(V[hi])))
        N[c, d, kind] += 1; small[c, d] = max(small[c, d], e[0]); big[c, d] = max(big[c, d], e[1])
        def note(k):
            bad[k] += 1; ex.setdefault(k, name)
        if d <= 3 and e[0] != 1: note("PART a")
        if d == 2 and e[1] > (c - 2) // 3: note("PART b")
        if d == 3 and c >= 9 and e[1] > c // 4 + (c + 1) // 4 - 2: note("PART c")
        # bracket exponent k corresponds to t^(-(k-3w)/4), that is to Regina's exponent -(k-3w)/2
        if conv is None:
            conv = [o for o in (0, 1) if {-(k - 3 * w) // 2: (-1) ** w * x for k, x in bracket(pd, [o] * c).items()} == V]
            assert len(conv) == 1; conv = conv[0]
        way = [conv] * c
        if c <= 11:
            nb += 1
            if {-(k - 3 * w) // 2: (-1) ** w * x for k, x in bracket(pd, way).items()} != V: note("own bracket differs from Regina")
        R = analyse(pd, way)
        if V.get(-(R["M"] - 3 * w) // 2, 0) != (-1) ** w * R["a"] or V.get(-(R["m"] - 3 * w) // 2, 0) != (-1) ** w * R["b"]: note("Bae-Morton")
        for k in steps(R, d, reduced(pd)): note(k)
        if d in (2, 3): gen[d, R["g"], (R["a"] != 0) + (R["b"] != 0), tuple(e) if max(e) < 3 else (e[0], ">=3")] += 1
print("knots", sum(N.values()), " non-alternating", sum(v for k, v in N.items() if k[2] == "n"), " with d<=3", sum(v for k, v in N.items() if k[1] <= 3), " non-alternating with 1<=d<=3", sum(v for k, v in N.items() if k[2] == "n" and k[1] <= 3))
print("own bracket compared with Regina on", nb, "knots")
print("failures:", dict(bad), ex)
for d in range(0, 6):
    cs = sorted({k[0] for k in N if k[1] == d})
    print("d", d, "| c: knots, largest smaller end, largest larger end |", "  ".join("%d: %d, %d, %d" % (c, N[c, d, "a"] + N[c, d, "n"], small[c, d], big[c, d]) for c in cs))
print("(d, genus of table drawing, extreme states that contribute, ends): knots")
for k in sorted(gen, key=str): print("  ", k, gen[k])
