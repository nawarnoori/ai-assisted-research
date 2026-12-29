# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""python3 finite_checks.py   (needs sympy)   The finite and symbolic checks used in the proofs."""
import itertools, collections, sympy as sp
from diagram import indep, rank2
# 1. every table M between inside and outside loops of rank r <= 3 without repeated rows, columns or zero rows, columns
for r in (1, 2, 3):
    vec = list(range(1, 1 << r)); found = collections.defaultdict(list)
    sets = [s for k in range(r, len(vec) + 1) for s in itertools.combinations(vec, k) if rank2([[v >> i & 1 for i in range(r)] for v in s]) == r]
    for R in sets:
        for C in sets:
            n = len(R); T = [[0] * (n + len(C)) for _ in range(n + len(C))]
            for i, x in enumerate(R):
                for j, y in enumerate(C): T[i][n + j] = T[n + j][i] = bin(x & y).count("1") & 1
            assert rank2(T) == 2 * r
            found[abs(indep(T))].append(len(T))
    print("rank of M", r, {v: (len(x), "patterns, fewest loops", min(x)) for v, x in sorted(found.items())})
# 2. two hexagons joined by every partial matching
hexa = [[int((i - j) % 6 in (1, 5)) for j in range(6)] for i in range(6)]; ranks = collections.Counter()
for k in range(7):
    for X in itertools.combinations(range(6), k):
        for Y in itertools.permutations(range(6), k):
            T = [hexa[i] + [0] * 6 for i in range(6)] + [[0] * 6 + hexa[i] for i in range(6)]
            for a, b in zip(X, Y): T[a][6 + b] = T[6 + b][a] = 1
            ranks[rank2(T)] += 1
print("two hexagons: matchings", sum(ranks.values()), "ranks", dict(sorted(ranks.items())))
# 3. bracket identity: r(1 + r(s)) = unit * (-1 + r(s + (-1))) for EVERY tangle s with bracket pair (x, y)
A, x, y = sp.symbols("A x y"); D = -A**2 - A**-2
add = lambda S, T: (S[0] * T[0], S[0] * T[1] + S[1] * T[0] + D * S[1] * T[1])
r = lambda S: (S[1], S[0]); plus, minus = (A, 1 / A), (1 / A, A)
for name, p, m in (("sign +", plus, minus), ("sign -", minus, plus)):
    L = r(add(p, r((x, y)))); Rr = add(m, r(add((x, y), m)))
    print("tangle identity,", name, [sp.factor(sp.simplify(Rr[i] / L[i])) for i in (0, 1)])
# 4. rings (-1/k, 2/3 repeated n times), k = 2, 3, 4: ends and span
def poly(e): return collections.Counter(e)
def mul(p, q):
    o = collections.defaultdict(int)
    for a, b in p.items():
        for c, d in q.items(): o[a + c] += b * d
    return {k: v for k, v in o.items() if v}
def plus_(*ps):
    o = collections.defaultdict(int)
    for p in ps:
        for k, v in p.items(): o[k] += v
    return {k: v for k, v in o.items() if v}
DD = {2: -1, -2: -1}
def ad(S, T): return mul(S[0], T[0]), plus_(mul(S[0], T[1]), mul(S[1], T[0]), mul(DD, mul(S[1], T[1])))
rr = lambda S: (S[1], S[0]); P, M = ({1: 1}, {-1: 1}), ({-1: 1}, {1: 1})
def ints(k, s):
    T = s
    for _ in range(k - 1): T = ad(T, s)
    return T
ok = True
for k in (2, 3, 4):
    minus_k = rr(ints(k, P))                              # -1/k
    tt = rr(ad(M, rr(ints(2, P))))                        # 2/3 = -1/(-1 - 1/2)
    for n in range(2, 11):
        T = minus_k
        for _ in range(n): T = ad(T, tt)
        b = plus_(mul(DD, T[0]), T[1]); lo, hi = min(b), max(b); c = k + 3 * n
        ok &= (hi - lo) // 4 == c - 2 and sorted((abs(b[lo]), abs(b[hi]))) == [1, n] and n == (c - 2) // 3
        ok &= abs(sum(v * (-1) ** ((e - lo) // 4) for e, v in b.items())) % 2 == 1      # determinant odd: a knot
print("rings (-1/k, 2/3^n), k=2,3,4, n=2..10: c-span=2, ends 1 and n=floor((c-2)/3), knots:", ok)
