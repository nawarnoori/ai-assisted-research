# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""Own implementation of: Kauffman bracket, state circles, loops (chords), Bae-Morton sums, nugatory test."""
import collections
JOIN = {0: ((0, 1), (2, 3)), 1: ((0, 3), (1, 2))}   # the two ways to open a crossing (slots in cyclic order)
def bracket(pd, way):
    """way[i]: which opening of crossing i has weight A.  Frontier method: state = pairing of open arcs."""
    states = {frozenset(): {0: 1}}
    left = list(range(len(pd))); seen = set(); order = []
    while left:                                      # next crossing: most arcs already open
        i = max(left, key=lambda j: sum(a in seen for a in pd[j])); left.remove(i); order.append(i); seen |= set(pd[i])
    for i in order:
        new = {}
        for pairs, poly in states.items():
            for o in (0, 1):
                w = 1 if o == way[i] else -1
                mate = {}
                for a, b in pairs: mate[a] = b; mate[b] = a
                loops = 0
                for s, u in JOIN[o]:
                    a, b = pd[i][s], pd[i][u]
                    if a == b: loops += 1; continue
                    # arcs already open end here; arcs not yet seen begin here
                    ea = mate.pop(a, None) if a in mate else None
                    if ea is not None:
                        if ea == b: mate.pop(b); loops += 1; continue
                        mate.pop(ea)
                    else: ea = a
                    eb = mate.pop(b, None) if b in mate else None
                    if eb is not None: mate.pop(eb)
                    else: eb = b
                    if ea == eb: loops += 1; continue
                    mate[ea] = eb; mate[eb] = ea
                q = {e + w: c for e, c in poly.items()}
                for _ in range(loops):
                    r = collections.defaultdict(int)
                    for e, c in q.items(): r[e + 2] -= c; r[e - 2] -= c
                    q = r
                key = frozenset((a, b) for a, b in mate.items() if a < b)
                t = new.setdefault(key, collections.defaultdict(int))
                for e, c in q.items(): t[e] += c
        states = new
    (p,) = states.values()                           # still has one factor (-A^2-A^-2) too many
    p = {e: c for e, c in p.items() if c}; out = {}
    while p:
        e = max(p); c = p[e]; out[e - 2] = -c
        for k in (e, e - 4):
            p[k] = p.get(k, 0) - c
            if not p[k]: del p[k]
    return out
def circles(pd, way):
    """Circles after opening crossing i by way[i]; list of loops (crossing, circle, foot, foot)."""
    ends = collections.defaultdict(list)
    for i, x in enumerate(pd):
        for s, a in enumerate(x): ends[a].append((i, s))
    part = [{s: u for p in JOIN[w] for s, u in (p, p[::-1])} for w in way]
    foot = collections.defaultdict(list); seen = set(); n = 0
    for i in range(len(pd)):
        for s in range(4):
            if (i, s) in seen: continue
            x, k = (i, s), 0
            while x not in seen:
                y = (x[0], part[x[0]][x[1]]); seen |= {x, y}; foot[x[0]].append((n, k)); k += 1
                e = ends[pd[y[0]][y[1]]]; x = e[1] if e[0] == y else e[0]
            n += 1
    return n, [(i, f[0][0], *sorted((f[0][1], f[1][1]))) for i, f in sorted(foot.items()) if f[0][0] == f[1][0]]
def table(loops):
    return [[int(a[1] == b[1] and (a[2] < b[2] < a[3]) != (a[2] < b[3] < a[3]) and a is not b) for b in loops] for a in loops]
def indep(M, live=None):
    """Sum of (-1)^|S| over sets S of pairwise not interlocking loops."""
    if live is None: live = tuple(range(len(M)))
    if not live: return 1
    v = max(live, key=lambda i: sum(M[i][j] for j in live))
    if not any(M[v][j] for j in live): return 0
    rest = tuple(j for j in live if j != v)
    return indep(M, rest) - indep(M, tuple(j for j in rest if not M[v][j]))
def rank2(M):
    rows = [sum(b << j for j, b in enumerate(r)) for r in M]; r = 0
    while rows:
        x = rows.pop()
        if x: r += 1; rows = [y ^ x if y & (x & -x) else y for y in rows]
    return r
def pieces(pd, without=None):
    par = {}
    def f(x):
        while par.setdefault(x, x) != x: x = par[x]
        return x
    for i, x in enumerate(pd):
        if i != without:
            for a in x: par[f(a)] = f(("c", i))
    if without is not None:
        for a in pd[without]: f(a)
    return len({f(x) for x in list(par)})
def reduced(pd): return all(len(set(x)) == 4 and pieces(pd, i) == 1 for i, x in enumerate(pd))
def analyse(pd, way):
    c = len(pd); A = list(way); B = [1 - w for w in way]
    sA, lA = circles(pd, A); sB, lB = circles(pd, B)
    g2 = c + 2 - sA - sB; assert g2 % 2 == 0
    TA, TB = table(lA), table(lB); P = [[int(a[0] == b[0]) for b in lB] for a in lA]
    big = [TA[i] + P[i] for i in range(len(lA))] + [[P[i][j] for i in range(len(lA))] + TB[j] for j in range(len(lB))]
    return dict(c=c, g=g2 // 2, M=c + 2 * sA - 2, m=-c - 2 * sB + 2, a=(-1) ** (sA - 1) * indep(TA), b=(-1) ** (sB - 1) * indep(TB),
                nA=len(lA), nB=len(lB), rA=rank2(TA), rB=rank2(TB), rank=rank2(big), P=sum(map(sum, P)))
def steps(R, d, red):
    """Checks every step of the proof on one diagram; returns the names of the steps that fail."""
    bad = []; g = R["g"]; a, b = abs(R["a"]), abs(R["b"])
    if R["rank"] > 2 * g: bad.append("rank>2g")
    if g <= 2 and max(a, b) > 2: bad.append("end>2 at genus<=2")
    if g <= 1 and max(a, b) > 1: bad.append("end>1 at genus<=1")
    if red and g == 2 and ((a == 2 and R["nB"]) or (b == 2 and R["nA"])): bad.append("hexagon side but other side has loops")
    if g == 3 and min(a, b) >= 2: bad.append("genus 3 both large")
    if red and g == 2 and d == 3 and sorted((a, b))[0] == 0 and max(a, b) != 1: bad.append("d=3 g=2 reached side")
    if (a != 0) + (b != 0) == 2 and d != g: bad.append("span")
    if (a != 0) + (b != 0) == 1 and d < g + 1: bad.append("span1")
    return bad
