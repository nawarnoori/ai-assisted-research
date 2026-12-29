# Used for: Remark rem:golden.
# Build and run: see README.md of the folder code.
"""D19: the fan pictures (counterexamples to Conjecture F), and Lemma 3 applied k times in a row.
usage: python3 D19_fan.py [rows files...]
Fan(m, h): T is a path of m-2 spine points s_1..s_(m-2); both end points carry two leaves, every inner point one leaf (m leaves).
The leaves in the order of the plane drawing are 0..m-1 with s_1 = {0, m-1}; H is the cycle through the leaves in the order of the drawing plus all chords from the leaf h.
value(G, k): k = 0 gives 1; else the smallest over all vertices with two neighbours and both orders of the sum over the two terms of
phi^(-rank loss after reduction) times the product of value(component, k-1). value(G, k) <= 1 for some k is all that the induction needs.
Lines: m, side pattern, hub, rank, f, |f|/phi^rank, pair (P), value for k = 1, 2, 3."""
import sys, random
from functools import lru_cache
src = open(__file__.replace('D19_fan', 'D19_verify')).read().split('rng = random.Random(7); nbad')[0]; exec(src)
def analyse(adj, kmax=3):
    V = frozenset(adj); f = make_f(adj); r = rank(adj, V); rng = random.Random(1)
    @lru_cache(None)
    def red(S):
        R = reduce(adj, S, rng); return None if R is None else (R, rank(adj, R), tuple(comps(adj, R)))
    @lru_cache(None)
    def val(S, k):
        if k == 0 or not S: return 1.0
        best = 9.0; rs = rank(adj, S)
        for v in S:
            N = adj[v] & S
            if len(N) != 2: continue
            for q in N:
                p = next(iter(N - {q})); t = 0
                for A in (S - {q} - adj[q], S - {q, p} - adj[p]):
                    R = red(frozenset(A))
                    if R is None: continue
                    w = PHI ** (R[1] - rs)
                    for c in R[2]: w *= val(c, k - 1)
                    t += w
                best = min(best, t)
        return best
    isred = not any(v != w and v[0] == w[0] and adj[w] <= adj[v] for v in V for w in V) and len(comps(adj, V)) == 1
    P = any(len(adj[v]) == 2 and any(len(adj[q]) == 2 for q in adj[v]) for v in V)
    return isred, r, f(V), P, [val(V, k) for k in range(1, kmax + 1)]
def fan(sides, h):
    """sides[i] says on which side of the spine the leaf of the inner spine point i+2 lies"""
    n = len(sides) + 2; spine = list(range(n)); leaf = {}; T = [(i, i + 1) for i in range(n - 1)]; k = n; up = []; dn = []
    def new(s, L):
        nonlocal k
        T.append((s, k)); L.append(k); k += 1
    new(0, up); new(0, dn)
    for i, s in enumerate(sides): new(i + 1, up if s else dn)
    new(n - 1, up); new(n - 1, dn)
    order = up + dn[::-1]; m = len(order); E = {frozenset((order[i], order[(i + 1) % m])) for i in range(m)} | {frozenset((order[h], x)) for x in order if x != order[h]}
    par = {b: a for a, b in T}; eid = {b: j for j, (a, b) in enumerate(T)}
    def up_path(v):
        s = set()
        while v in par: s ^= {eid[v]}; v = par[v]
        return s
    adj = {}
    for i, e in enumerate(sorted(tuple(sorted(e)) for e in E)):
        for j in up_path(e[0]) ^ up_path(e[1]): adj.setdefault(f'x{i:02d}', set()).add(f'y{j:02d}'); adj.setdefault(f'y{j:02d}', set()).add(f'x{i:02d}')
    return adj, order[h]
if __name__ == '__main__':
    import itertools
    tot = 0
    for m in range(5, 11):
        for sides in itertools.product((0, 1), repeat=m - 4):
            for h in range(m):
                adj, hub = fan(sides, h); a = analyse(adj, 1)
                if a[0] and not a[3] and a[4][0] > 1 + 1e-9: tot += 1; a = analyse(adj); print('fan leaves', m, 'sides', ''.join(map(str, sides)), 'hub at spine point', hub - m + 2 - 1 if hub - m + 2 >= 2 else 'end', 'rank', a[1], 'f', a[2], 'quotient %.4f' % (abs(a[2]) / PHI ** a[1]), 'values k=1,2,3', [round(x, 4) for x in a[4]])
    print('fans with at most 10 leaves without a good step:', tot)
    for m in range(9, 20):
        s = tuple([1] * ((m - 5) // 2) + [0] + [1] * (m - 4 - (m - 5) // 2 - 1)); g = 0
        for h in range(m):
            adj, hub = fan(s, h); a = analyse(adj, 1)
            if a[0] and not a[3] and a[4][0] > 1 + 1e-9: g += 1; print('large fan leaves', m, 'sides', ''.join(map(str, s)), 'h', h, 'rank', a[1], 'f', a[2], 'value k=2', round(analyse(adj, 2)[4][1], 4))
    worst = [0, 0, 0]
    for path in sys.argv[1:]:
        for num, line in enumerate(l for l in open(path) if l.strip()):
            adj = {}
            for i, w in enumerate(map(int, line.split())):
                for j in range(64):
                    if w >> j & 1: adj.setdefault(f'x{i:02d}', set()).add(f'y{j:02d}'); adj.setdefault(f'y{j:02d}', set()).add(f'x{i:02d}')
            a = analyse(adj); worst = [max(x, y) for x, y in zip(worst, a[4])]
            if a[4][1] > 1: print(path, 'line', num + 1, 'values', a[4])
    print('largest values for k = 1, 2, 3 over the files:', worst)
