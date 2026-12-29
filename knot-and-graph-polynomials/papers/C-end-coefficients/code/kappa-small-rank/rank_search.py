# Used for: Proposition prop:values, ranks 3 and 4 (third and fourth program).
# Build and run: sage -python FILE.
"""Stage 1 of the search for c(r): every pair (X, Y) of sets of non-zero vectors of F_2^r, with X
taken up to the action of GL(r, 2). The bipartite graph has X and Y as its classes, and x ~ y when
x.y = 1. For each pair the program computes f = sum over independent sets C of (-1)^|C| by the
covering formula f = sum over S in X with N(S) = all of Y of (-1)^|S| (paper 4, proof of Lemma 4.1(3)),
for all Y at once by a superset-sum transform. It writes every pair with |f| >= THRESHOLD whose graph is
connected and has no vertex w with N(w) inside N(v) for another v of the same class (Lemma 2.2(3));
other graphs have the same f as a smaller induced subgraph, or f = 0, or are products of smaller ones.

Usage: python3 rank_search.py r THRESHOLD OUTFILE
Output lines: |f| f X-mask Y-mask (bit v-1 set when vector v is in the set).
"""
import sys, itertools
import numpy as np

r, thr, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
V = list(range(1, 1 << r)); n = len(V)
dot = lambda a, b: bin(a & b).count("1") & 1
nbr = [sum(1 << (j) for j, y in enumerate(V) if dot(x, y)) for x in V]   # neighbours of x among all Y

def apply(M, x):  # M is a list of r column vectors (ints); returns M x
    y = 0
    for i in range(r):
        if x >> i & 1:
            y ^= M[i]
    return y

def rank(vs):
    vs, k = list(vs), 0
    while vs:
        x = vs.pop()
        if x:
            k += 1
            vs = [y ^ x if y & (x & -x) else y for y in vs]
    return k

group = [M for M in itertools.product(V, repeat=r) if rank(M) == r]
perms = [[V.index(apply(M, v)) for v in V] for M in group]
seen = np.zeros(1 << n, dtype=bool); reps = []
for X in range(1 << n):
    if seen[X]:
        continue
    reps.append(X)
    for p in perms:
        seen[sum(1 << p[i] for i in range(n) if X >> i & 1)] = True
print("r", r, "group order", len(group), "orbits of X", len(reps), flush=True)

popc = np.array([bin(i).count("1") for i in range(1 << n)])
ally = np.arange(1 << n)
dist = {}; kept = 0
with open(out, "w") as fh:
    for X in reps:
        xs = [i for i in range(n) if X >> i & 1]; k = len(xs)
        cov = np.zeros(1 << k, dtype=np.int64); sign = np.ones(1 << k, dtype=np.int64)
        for b, i in enumerate(xs):
            cov[1 << b: 2 << b] = cov[0: 1 << b] | nbr[i]
            sign[1 << b: 2 << b] = -sign[0: 1 << b]
        g = np.bincount(cov, weights=sign, minlength=1 << n).astype(np.int64)
        for b in range(n):                       # superset sums: g[Y] = sum over Z containing Y
            idx = ally[(ally >> b & 1) == 0]
            g[idx] += g[idx | (1 << b)]
        for v in np.unique(np.abs(g)):
            dist[int(v)] = dist.get(int(v), 0) + int((np.abs(g) == v).sum())
        for Y in np.nonzero(np.abs(g) >= thr)[0]:
            Y = int(Y); ys = [j for j in range(n) if Y >> j & 1]
            NX = {i: nbr[i] & Y for i in xs}                      # neighbourhoods inside Y
            NY = {j: sum(1 << i for i in xs if nbr[i] >> j & 1) for j in ys}
            if any(NX[a] & ~NX[b] == 0 and a != b for a in xs for b in xs):
                continue
            if any(NY[a] & ~NY[b] == 0 and a != b for a in ys for b in ys):
                continue
            comp, stack = {("x", xs[0])}, [("x", xs[0])]
            while stack:
                s, v = stack.pop()
                nb = [("y", j) for j in ys if NX[v] >> j & 1] if s == "x" else [("x", i) for i in xs if NY[v] >> i & 1]
                for w in nb:
                    if w not in comp:
                        comp.add(w); stack.append(w)
            if len(comp) != k + len(ys):
                continue
            kept += 1
            fh.write(f"{abs(int(g[Y]))} {int(g[Y])} {X} {Y}\n")
print("distribution of |f| over (X orbit, Y):", dict(sorted(dist.items())))
print("kept (connected, no dominated vertex, |f| >=", thr, "):", kept)
