# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""python3 F_finite.py   Second referee's own finite checks (standard library only)."""
import itertools, collections
def f(adj, live):                                   # sum of (-1)^|S| over independent S
    if not live: return 1
    v = next(iter(live)); r = live - {v}
    return f(adj, r) - f(adj, r - adj[v])
def rank(rows):
    rows = list(rows); r = 0
    while rows:
        x = rows.pop()
        if x: r += 1; b = x & -x; rows = [y ^ x if y & b else y for y in rows]
    return r
# 1. Every bipartite interlocking table: inside loops i, outside loops j, matrix M over Z/2.  No reduction used: all matrices up to
#    size 4 x 4 (repeated and zero rows allowed), sorted by the rank of the whole table = 2 rank M.
T = collections.defaultdict(collections.Counter); fewest = {}
for p in range(0, 5):
    for q in range(0, 5):
        for rows in itertools.combinations_with_replacement(range(1 << q), p):
            adj = {i: set() for i in range(p + q)}
            for i, x in enumerate(rows):
                for j in range(q):
                    if x >> j & 1: adj[i].add(p + j); adj[p + j].add(i)
            v = abs(f(adj, frozenset(range(p + q)))); r = 2 * rank(rows); T[r][v] += 1
            fewest[r, v] = min(fewest.get((r, v), 99), p + q)
for r in sorted(T): print("no reduction, sides <= 4, rank", r, "|sum|: count", dict(sorted(T[r].items())), "fewest loops", {v: fewest[r, v] for v in sorted(T[r])})
# 2. Distinct non-zero rows and columns: rows = x_i, columns = y_j in (Z/2)^r, M = x.y ; all spanning subsets, r = 2 and 3.
for r in (1, 2, 3):
    pts = range(1, 1 << r); span = [s for k in range(r, 1 << r) for s in itertools.combinations(pts, k) if rank(s) == r]
    C = collections.defaultdict(list)
    for X in span:
        for Y in span:
            adj = {("x", x): {("y", y) for y in Y if bin(x & y).count("1") & 1} for x in X}
            adj.update({("y", y): {("x", x) for x in X if bin(x & y).count("1") & 1} for y in Y})
            C[abs(f(adj, frozenset(adj)))].append((len(X) + len(Y), sorted(len(a) for a in adj.values())))
    print("reduced tables, rank", 2 * r, {v: (len(L), "fewest loops", min(L)[0]) for v, L in sorted(C.items())}, "the size-2 cases for rank 4:", C[2] if r == 2 else "-")
# 3. every partial matching between two hexagons
h = [(1 << (i + 1) % 6) | (1 << (i - 1) % 6) for i in range(6)]; R = collections.Counter()
for k in range(7):
    for X in itertools.combinations(range(6), k):
        for Y in itertools.permutations(range(6), k):
            m = h + [x << 6 for x in h]
            for a, b in zip(X, Y): m[a] ^= 1 << (6 + b); m[6 + b] ^= 1 << a
            R[rank(m)] += 1
print("two hexagons joined by a matching: rank counts", dict(R), "total", sum(R.values()))
# 4. brackets of two-string tangles as pairs of Laurent polynomials (coefficient of the two crossingless tangles)
def mul(p, q):
    o = collections.Counter()
    for a, x in p.items():
        for b, y in q.items(): o[a + b] += x * y
    return +o + collections.Counter() if False else {k: v for k, v in o.items() if v}
def add(*ps):
    o = collections.defaultdict(int)
    for p in ps:
        for k, v in p.items(): o[k] += v
    return {k: v for k, v in o.items() if v}
DEL = {2: -1, -2: -1}
def plus(S, U): return (mul(S[0], U[0]), add(mul(S[0], U[1]), mul(S[1], U[0]), mul(DEL, mul(S[1], U[1]))))   # S[0]: ==, S[1]: )(
turn = lambda S: (S[1], S[0]); P = ({1: 1}, {-1: 1}); N = ({-1: 1}, {1: 1}); ONE, ZERO = {0: 1}, {}
# linear in s, so checking the two crossingless tangles proves it for every tangle s
for nm, p, n in (("P", P, N), ("N", N, P)):
    for s in ((ONE, ZERO), (ZERO, ONE)):
        L = turn(plus(p, turn(s))); Rr = plus(n, turn(plus(s, n)))
        print("tangle identity", nm, "basis", s, "left", L, "right", Rr)
def bracket(ts):
    t = ts[0]
    for u in ts[1:]: t = plus(t, u)
    return add(mul(DEL, t[0]), t[1])                 # close to a ring
def rep(k, s):
    t = s
    for _ in range(k - 1): t = plus(t, s)
    return t
def ends(b): lo, hi = min(b), max(b); return (hi - lo) // 4, sorted((abs(b[lo]), abs(b[hi])))
def det(b): lo = min(b); return abs(sum(v * (-1) ** ((e - lo) // 4) for e, v in b.items()))
two3 = turn(plus(N, turn(rep(2, P)))); half = turn(rep(2, N))
ok = True
for n in range(2, 14):
    for k in (2, 3, 4):
        b = bracket([turn(rep(k, P))] + [two3] * n); c = 3 * n + k
        ok &= ends(b) == (c - 2, [1, n]) and det(b) == 3 ** (n - 1) * (2 * n * k - 3) and n == (c - 2) // 3
    for k in (2, 3):
        b = bracket([turn(rep(k, P))] + [half] * n); c = 2 * n + k
        ok &= ends(b) == (c - 2, [1, n]) and det(b) == 2 ** (n - 1) * (n * k - 2) and n == (c - 2) // 2
print("rings (-1/k, 2/3^n) and (-1/k, 1/2^n), n = 2..13: span c-2, ends 1 and n, determinants as in the report:", ok)
# 5. Lemma 2.11 of 2404.03463v3.  Two round circles, one lying over the other, crossing twice; and its n-fold parallel.
def pw(p, k):
    o = {0: 1}
    for _ in range(k): o = mul(o, p)
    return o
