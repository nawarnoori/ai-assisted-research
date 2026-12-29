# Used for: Theorem thm:twelve and Remark rem:thirteen (kappa(13) = 377), and the last row of Table tab:refined.
# Build and run: see README.md of the folder code. The method is explained in METHOD.md.
"""Tests the graphs printed by W_direct and compares them with a stored list of the paper.
Every graph is tested with code that W_direct does not use: rank, reducedness, at least two neighbours, |f| as a sum over covering subsets of X.
Isomorphism: canonical form by refinement of colours and branching (classes may be exchanged).
usage: W_lists.py THRESHOLD CLASS OURS... -- STORED...     CLASS: size of the smaller class, or 0 for all"""
import sys
from collections import Counter
def f_cover(rows, n):
    left = [sum(r >> j & 1 for r in rows) for j in range(n)]
    states = {0: 1}                       # covered columns that still matter -> signed count
    for r in rows:
        new = Counter(states)
        for s, c in states.items(): new[s | r] -= c
        for j in range(n):
            if r >> j & 1:
                left[j] -= 1
                if left[j] == 0:           # column j must be covered now
                    t = Counter()
                    for s, c in new.items():
                        if s >> j & 1: t[s & ~(1 << j)] += c
                    new = t
        states = {s: c for s, c in new.items() if c}
    return abs(states.get(0, 0))
def rank(rows):
    basis = {}
    for r in rows:
        while r:
            h = r.bit_length()
            if h not in basis: basis[h] = r; break
            r ^= basis[h]
    return len(basis)
def canon1(rows, n):
    m = len(rows); V = n + m
    adj = [[n + i for i in range(m) if rows[i] >> j & 1] for j in range(n)] + [[j for j in range(n) if rows[i] >> j & 1] for i in range(m)]
    def refine(col):
        k = len(set(col))
        while True:
            key = [(col[v], tuple(sorted(col[u] for u in adj[v]))) for v in range(V)]
            name = {x: i for i, x in enumerate(sorted(set(key)))}
            col = [name[x] for x in key]
            if len(name) == k: return col
            k = len(name)
    def go(col):
        col = refine(col); c = Counter(col)
        many = [x for x in c if c[x] > 1]
        if not many: return tuple(sorted((min(col[u], col[v]), max(col[u], col[v])) for v in range(n) for u in adj[v]))
        x = min(many, key=lambda y: (c[y], y)); best = None
        for v in range(V):
            if col[v] == x:
                t = go([2 * y + (1 if i == v or y != x else 0) for i, y in enumerate(col)])
                if best is None or t < best: best = t
        return best
    return (V, go([0] * V))
def canon(rows, n):
    """The canonical forms of the components, sorted. Without this split a graph with several components takes far too long."""
    rest, out = list(rows), []
    while rest:
        cols, part = rest[0], []
        while True:
            more = [r for r in rest if r & cols]
            new = cols
            for r in more: new |= r
            part = more
            if new == cols: break
            cols = new
        rest = [r for r in rest if not r & cols]
        js = [j for j in range(n) if cols >> j & 1]
        out.append(canon1([sum(1 << i for i, j in enumerate(js) if r >> j & 1) for r in part], len(js)))
    return tuple(sorted(out))
t, cls = int(sys.argv[1]), int(sys.argv[2]); k = sys.argv.index("--")
def load(names, tag, check):
    out, lines = {}, 0
    for name in names:
        for line in open(name):
            w = line.split()
            if not w or (tag and w[0] != "G") or (not tag and not w[0].isdigit()): continue
            r, n, m, f, *rows = map(int, w[1:] if tag else w)
            if f < t or (cls and n != cls): continue
            lines += 1; assert len(rows) == m
            key = canon(rows, n)
            if key in out: assert out[key][0] == f; continue
            if check:
                cols = [sum(1 << i for i in range(m) if rows[i] >> j & 1) for j in range(n)]
                assert rank(rows) == r and f_cover(rows, n) == f
                for side in (rows, cols):
                    assert all(bin(a).count("1") >= 2 for a in side)
                    assert not any(a & ~b == 0 for i, a in enumerate(side) for j, b in enumerate(side) if i != j)
            out[key] = (f, n, m)
    return out, lines
a, la = load(sys.argv[3:k], True, True); b, lb = load(sys.argv[k + 1:], False, True)
print(f"|f| >= {t}, smaller class {cls or 'any'}: ours {len(a)} graphs ({la} lines), stored {len(b)} graphs ({lb} lines), only ours {len(a.keys()-b.keys())}, only stored {len(b.keys()-a.keys())}")
print("values", dict(sorted(Counter(v[0] for v in a.values()).items())))
import os
if os.environ.get("DEDUP"):                # our graphs, one line for each class, in the form that program F reads
    seen, out = set(), open(os.environ["DEDUP"], "w")
    for name in sys.argv[3:k]:
        for line in open(name):
            w = line.split()
            if not w or w[0] != "G" or int(w[4]) < t or (cls and int(w[2]) != cls): continue
            key = canon(list(map(int, w[5:])), int(w[2]))
            if key not in seen: seen.add(key); print(*w[1:], file=out)
