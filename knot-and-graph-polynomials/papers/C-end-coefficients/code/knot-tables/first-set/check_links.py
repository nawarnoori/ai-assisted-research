# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""python3 check_links.py DUMP COUNT SEED   Random link drawings made from alternating table knots by opening 0 to 4
crossings and changing 0 to 5 crossings.  Tests, for every connected drawing D with c(D) - span V <= 3, that one end is +-1,
and every proof step.  No table of links and no crossing number is needed: c(L) <= c(D)."""
import sys, random, collections
from diagram import *
rnd = random.Random(int(sys.argv[3])); pds = []
for line in open(sys.argv[1]):
    n, c, w, pd, V = line.split("|")
    if "a" in n and 7 <= int(c) <= 13: pds.append([tuple(map(int, x.split(","))) for x in pd.split(";")])
def comps(pd):
    par = {}
    def f(x):
        while par.setdefault(x, x) != x: x = par[x]
        return x
    for x in pd: par[f(x[0])] = f(x[2]); par[f(x[1])] = f(x[3])
    return len({f(a) for x in pd for a in x})
def opened(pd, way, i, o):
    ren = {}
    x = pd[i]; pd = pd[:i] + pd[i + 1:]; way = way[:i] + way[i + 1:]
    for s, u in JOIN[o]:
        a, b = x[s], x[u]
        while a in ren: a = ren[a]
        while b in ren: b = ren[b]
        if a == b: return None
        ren[b] = a
    def g(a):
        while a in ren: a = ren[a]
        return a
    return [tuple(map(g, y)) for y in pd], way
N = collections.Counter(); bad = collections.Counter(); ex = {}; big = collections.defaultdict(int)
for _ in range(int(sys.argv[2])):
    pd = rnd.choice(pds); way = [0] * len(pd)
    ok = True
    for _ in range(rnd.randrange(5)):
        r = opened(pd, way, rnd.randrange(len(pd)), rnd.randrange(2))
        if r is None or len(r[0]) < 4: ok = False; break
        pd, way = r
    if not ok or pieces(pd) != 1: N["thrown away"] += 1; continue
    for i in rnd.sample(range(len(pd)), min(len(pd), rnd.randrange(6))): way[i] ^= 1
    p = bracket(pd, way); c = len(pd); lo, hi = min(p), max(p); d = c - (hi - lo) // 4; R = analyse(pd, way)
    e = sorted((abs(p[lo]), abs(p[hi]))); red = reduced(pd); l = "knot" if comps(pd) == 1 else "link"
    N["drawings"] += 1; N[l, "c-span", min(d, 4)] += 1
    def note(k): bad[k] += 1; ex.setdefault(k, (pd, way))
    if d <= 3 and e[0] != 1: note("PART a")
    if d == 2 and e[1] > 1 and e[1] > (c - 2) // (3 if l == "knot" else 2): note("PART b")
    if d == 2: big[l, c] = max(big[l, c], e[1])
    if p.get(R["M"], 0) != R["a"] or p.get(R["m"], 0) != R["b"]: note("Bae-Morton")
    for k in steps(R, d, red): note(k)
    if red and R["g"] == 2 and 2 in (abs(R["a"]), abs(R["b"])): N["reduced, genus 2, one end 2"] += 1
    if R["g"] == 3 and R["a"] and R["b"]: N["genus 3, both extreme states contribute"] += 1
for k in sorted(N, key=str): print(k, N[k])
print("failures:", dict(bad), ex)
print("c-span=2, largest end:", dict(sorted(big.items())))
