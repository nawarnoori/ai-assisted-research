# Used for: Proposition prop:fans and Remark rem:golden.
# Build and run: see README.md of the folder code.
# D18_fan_check.py: an independent check of Theorem 6 of report D18 and of the two terms in its proof.
# For every fan with N leaves (5 <= N <= NMAX) and apex l_j with a = j >= 1 and b = N-1-j >= 1 it builds the bipartite
# graph from the definition (not with D18_fan.py or D18_F), computes f by the recursion f(G) = f(G - v) - f(G - N[v]),
# and compares:  f(G) with (-1)^(a+b) ab + chi(a) chi(b),  f(G - e) with (-1)^(a+b) ab,  f(G - N[e]) with -chi(a) chi(b),
# where e is the tree edge at the apex.
# Usage: python3 D18_fan_check.py NMAX
import sys
from functools import lru_cache

def fan(N, j):
    # points: leaves 0..N-1, spine points N+1..N+N-2 (spine point s_i is N+i)
    hang = lambda i: N + min(max(i, 1), N - 2)
    tree = [(N + i, N + i + 1) for i in range(1, N - 2)] + [(hang(i), i) for i in range(N)]
    adj = {}
    for x, y in tree: adj.setdefault(x, []).append(y); adj.setdefault(y, []).append(x)
    def path(x, y):
        prev = {x: None}; todo = [x]
        while todo:
            u = todo.pop()
            for w in adj[u]:
                if w not in prev: prev[w] = u; todo.append(w)
        res = []
        while prev[y] is not None: res.append(frozenset((y, prev[y]))); y = prev[y]
        return res
    chords = {frozenset((i, (i + 1) % N)) for i in range(N)} | {frozenset((j, k)) for k in range(N) if k != j}
    chords = sorted(tuple(sorted(c)) for c in chords)
    index = {frozenset(t): i for i, t in enumerate(tree)}
    nb = [sum(1 << index[t] for t in path(*c)) for c in chords]      # neighbours of every chord, as a set of tree edges
    return nb, len(tree), index[frozenset((hang(j), j))]

def f_value(nb, alive_tree):
    # the sum of (-1)^|S| over the sets S of chords whose paths cover all tree edges of alive_tree (Lemma 5),
    # computed by the recursion over the chords with a table
    nb = tuple(x & alive_tree for x in nb)
    @lru_cache(maxsize=None)
    def go(i, covered):
        if i == len(nb): return 1 if covered == alive_tree else 0
        return go(i + 1, covered) - go(i + 1, covered | nb[i])
    return go(0, 0)

chi = lambda n: (0, 1, -1)[n % 3]
bad = 0; count = 0
for N in range(5, int(sys.argv[1]) + 1):
    for j in range(1, N - 1):
        a, b = j, N - 1 - j
        nb, m, e = fan(N, j)
        full = (1 << m) - 1
        f = f_value(nb, full)
        f_minus_e = f_value(nb, full & ~(1 << e))
        f_minus_Ne = f_value([x for x in nb if not x >> e & 1], full & ~(1 << e))
        ok = f == (-1) ** (a + b) * a * b + chi(a) * chi(b) and f_minus_e == (-1) ** (a + b) * a * b and f_minus_Ne == -chi(a) * chi(b) and f == f_minus_e - f_minus_Ne
        count += 1; bad += not ok
        if not ok: print('DIFFERENT', N, j, f, f_minus_e, f_minus_Ne)
print('fans checked:', count, '; with a difference:', bad)
