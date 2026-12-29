# Used for: Remark rem:golden.
# Build and run: see README.md of the folder code.
"""D19: second, separate check of the counterexamples to Conjecture F (no code shared with D19_check.cpp).
usage: python3 D19_verify.py D19_counterexamples_rows.txt      (one graph per line: for each vertex x the set of its y as a binary number)
For each graph: (a) a chord diagram is built, chord by chord, and its crossings are compared with the graph, so the graph is a circle graph;
(b) a tree T and chords H are read off from the diagram and T + H is drawn without crossings: T is the tree of the regions of the disc
cut by the chords y, and x joins the regions of its two ends; (c) reduced, connected, rank, f; (d) at every vertex with two neighbours,
both orders: the two terms are reduced in 5 random orders and ranks and f are computed; (e) other steps: (T1) at every vertex, and Lemma 3 followed by one more step."""
import sys, random
from functools import lru_cache
PHI = (1 + 5 ** .5) / 2
def rank(adj, V):
    rows = [[w for w in adj[v] if w in V] for v in V if v[0] == 'x']; piv = {}; r = 0
    for row in rows:
        s = set(row)
        while s:
            m = max(s)
            if m in piv: s ^= piv[m]
            else: piv[m] = s; r += 1; break
    return r
def comps(adj, V):
    V = set(V); out = []
    while V:
        st = [V.pop()]; c = set(st)
        while st:
            for w in adj[st.pop()]:
                if w in V: V.remove(w); c.add(w); st.append(w)
        out.append(frozenset(c))
    return out
def make_f(adj):
    @lru_cache(None)
    def f(V):
        if not V: return 1
        cs = comps(adj, V)
        if len(cs) > 1:
            p = 1
            for c in cs: p *= f(c)
            return p
        if len(V) == 1: return 0
        v = max(sorted(V), key=lambda u: len(adj[u] & V))     # T1 only, no reduction rule
        return f(V - {v}) - f(V - {v} - adj[v])
    return f
def reduce(adj, V, rng):
    """returns None when a vertex without neighbours appears (f = 0)"""
    V = set(V)
    while True:
        N = {v: adj[v] & V for v in V}
        if any(not n for n in N.values()): return None
        mv = [v for v in V for w in V if v != w and v[0] == w[0] and N[w] <= N[v]]
        if mv: V.remove(rng.choice(mv)); continue
        e = [v for v in V if len(N[v]) == 1]
        if not e: return frozenset(V)
        v = rng.choice(e); V -= {v} | N[v]
def diagram(adj):
    """insert the chords one at a time; keep all double-occurrence words with the right crossings"""
    order = [min(adj)]
    while len(order) < len(adj):
        order.append(max((v for v in sorted(adj) if v not in order), key=lambda v: len(adj[v] & set(order))))
    words = [()]
    for v in order:
        new = set()
        for w in words:
            want = adj[v] & set(w); L = len(w)
            for i in range(L + 1):
                odd = set()
                for j in range(i, L + 1):
                    if j > i: odd ^= {w[j - 1]}
                    if odd == want: new.add(w[:i] + (v,) + w[i:j] + (v,) + w[j:])
        seen = {}
        for w in new:                                          # one word for each class under rotation and reflection
            k = w.index(order[0]); c = []
            for u in (w, w[::-1]):
                for i in range(len(u)):
                    if u[i] == order[0]: c.append(u[i:] + u[:i])
            seen[min(c)] = 1
        words = list(seen)
        if not words: return None
        if len(words) > 3000: words = words[:3000]
    w = words[0]; pos = {}
    for i, v in enumerate(w): pos.setdefault(v, []).append(i)
    for u in adj:
        for v in adj:
            if u < v:
                (a, b), (c, d) = pos[u], pos[v]; assert ((a < c < b) != (a < d < b)) == (v in adj[u]), 'crossings differ'
    return w
def picture(w):
    """regions of the disc cut by the chords y; tree edges = y, chords = x"""
    stack = [0]; n = 1; T = {}; at = {}; where = []; opened = {}
    for v in w:
        if v[0] == 'y':
            if v in opened: stack.pop(); 
            else: opened[v] = 1; T[v] = (stack[-1], n); stack.append(n); n += 1
        else: at.setdefault(v, []).append(stack[-1])
    return n, T, at
def value(adj, V, r, rng):
    """smallest sum of phi^(-loss) over the steps of Lemma 3 (terms reduced), of (P), and of (T1) at any vertex, for a reduced connected graph"""
    best = {'L3': 99, 'T1': 99}
    def w(S):
        R = reduce(adj, S, rng); return 0 if R is None else PHI ** (rank(adj, R) - r)
    for v in V:
        N = adj[v] & V; best['T1'] = min(best['T1'], w(V - {v}) + w(V - {v} - N))
        if len(N) == 2:
            for q in N:
                p = next(iter(N - {q})); best['L3'] = min(best['L3'], w(V - {q} - adj[q]) + w(V - {q, p} - adj[p]))
                if len(adj[q] & V) == 2: best['P'] = 1
    return best
rng = random.Random(7); nbad = 0; lines = [l for l in open(sys.argv[1]) if l.strip()]
allbest = []
for num, line in enumerate(lines, 1):
    rows = [int(t) for t in line.split()]; adj = {}
    for i, m in enumerate(rows):
        for j in range(64):
            if m >> j & 1: adj.setdefault(f'x{i:02d}', set()).add(f'y{j:02d}'); adj.setdefault(f'y{j:02d}', set()).add(f'x{i:02d}')
    V = frozenset(adj); f = make_f(adj); r = rank(adj, V); assert len(comps(adj, V)) == 1
    assert not any(v != w and v[0] == w[0] and adj[w] <= adj[v] for v in V for w in V), 'not reduced'
    w = diagram(adj); assert w, 'no chord diagram found'
    n, T, at = picture(w)
    two = [v for v in V if len(adj[v]) == 2]; P = any(len(adj[q]) == 2 for v in two for q in adj[v]); good = 0; second = 99
    for v in two:
        for q in adj[v]:
            p = next(iter(adj[v] - {q})); t = [V - {q} - adj[q], V - {q, p} - adj[p]]; assert f(V) == -f(t[0]) - f(t[1])
            ls = []; inner = []
            for S in t:
                R = [reduce(adj, S, rng) for _ in range(5)]; k = {None if x is None else r - rank(adj, x) for x in R}; assert len(k) == 1; ls.append(k.pop())
                if R[0] is not None:
                    assert abs(f(R[0])) == abs(f(S)); s = 1
                    for c in comps(adj, R[0]):
                        b = value(adj, c, rank(adj, c), rng); s = min(s, b['L3'], b.get('P', 9))
                    inner.append(PHI ** (rank(adj, R[0]) - r) * s)
            good += None in ls or max(ls) >= 2; second = min(second, sum(inner))
    b = value(adj, V, r, rng); allbest.append((b['L3'], b['T1'], second))
    ok = not P and not good; nbad += ok
    print(f'graph {num}: |X| {len(rows)} |Y| {n - 1} points {n} rank {r} f {f(V)} phi^rank {PHI ** r:.2f} vertices with two neighbours {len(two)} pair(P) {P} good orders {good} counterexample {ok}'
          f' | best sum Lemma3 {b["L3"]:.4f}, best sum (T1) at any vertex {b["T1"]:.4f}, best sum Lemma 3 then one more step in each term {second:.4f}')
    print('   word:', ' '.join(w)); print('   T:', ' '.join(f'{a}-{c}' for a, c in T.values()), '; H:', ' '.join(f'{a}-{c}' for a, c in at.values()))
print(f'{nbad} of {len(lines)} graphs are counterexamples to Conjecture F; largest best sums (Lemma 3, T1, two levels):', [round(max(c), 4) for c in zip(*allbest)])
