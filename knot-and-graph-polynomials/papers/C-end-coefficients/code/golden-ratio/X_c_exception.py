# Used for: Proposition prop:fans and Remark rem:golden.
# Build and run: see README.md of the folder code.
"""Referee's own check of the picture in Remark A.4 (the exception for rho = 8) and of the Fibonacci
chains of Section 9.3 as far as the remark uses them.  No code of the package is used."""
from itertools import combinations
def picture(npoints, tree, H):
    """bipartite graph of a picture: Y = edges of the tree, X = edges of H; x is adjacent to y if y lies on the tree path of x."""
    nb = {p: [] for p in range(npoints)}
    for i, (a, b) in enumerate(tree): nb[a].append((b, i)); nb[b].append((a, i))
    def path(a, b):
        stack = [(a, -1, 0)]
        while stack:
            p, parent, mask = stack.pop()
            if p == b: return mask
            for q, i in nb[p]:
                if q != parent: stack.append((q, p, mask | 1 << i))
    return [path(a, b) for a, b in H], len(tree)        # rows: masks over Y
def f_of(rows, ny):
    full = (1 << ny) - 1; total = 0; n = len(rows); cover = [0] * (1 << n)
    for S in range(1 << n):
        if S: low = (S & -S).bit_length() - 1; cover[S] = cover[S & (S - 1)] | rows[low]
        if cover[S] == full: total += -1 if bin(S).count("1") & 1 else 1
    return total
def rank2(rows):
    rows = list(rows); r = 0
    for i in range(len(rows)):
        if not rows[i]: continue
        p = rows[i] & -rows[i]; r += 1
        for j in range(i + 1, len(rows)):
            if rows[j] & p: rows[j] ^= rows[i]
    return r
def edges_of(rows, ny): return {("x", i): {("y", j) for j in range(ny) if rows[i] >> j & 1} for i in range(len(rows))}
def graph(rows, ny):
    adj = {("x", i): set() for i in range(len(rows))}; adj.update({("y", j): set() for j in range(ny)})
    for i, r in enumerate(rows):
        for j in range(ny):
            if r >> j & 1: adj[("x", i)].add(("y", j)); adj[("y", j)].add(("x", i))
    return adj
def minus(adj, gone): return {v: adj[v] - gone for v in adj if v not in gone}
def f_adj(adj):
    xs = sorted(v for v in adj if v[0] == "x"); ys = sorted(v for v in adj if v[0] == "y"); pos = {y: j for j, y in enumerate(ys)}
    return f_of([sum(1 << pos[y] for y in adj[x]) for x in xs], len(ys))
def rho_adj(adj):
    xs = sorted(v for v in adj if v[0] == "x"); ys = sorted(v for v in adj if v[0] == "y"); pos = {y: j for j, y in enumerate(ys)}
    return rank2([sum(1 << pos[y] for y in adj[x]) for x in xs])
def reduce_(adj):
    """delete v when some w in the same class, w != v, has N(w) inside N(v); returns None if an isolated vertex occurs (then f = 0)."""
    adj = {v: set(n) for v, n in adj.items()}
    while True:
        if any(not n for n in adj.values()): return None
        hit = None
        for v in adj:
            for w in adj:
                if w != v and w[0] == v[0] and adj[w] <= adj[v]: hit = v; break
            if hit: break
        if not hit: return adj
        adj = minus(adj, {hit})
def without_single_edges(adj):
    gone = {v for v in adj if len(adj[v]) == 1 and len(adj[next(iter(adj[v]))]) == 1}
    return minus(adj, gone)
def connected(adj):
    if not adj: return True
    seen = set(); todo = [next(iter(adj))]
    while todo:
        v = todo.pop()
        if v in seen: continue
        seen.add(v); todo.extend(adj[v])
    return len(seen) == len(adj)

tree = [(i, i + 1) for i in range(8)] + [(i, 16 - i) for i in range(1, 8)]
cycle = [0, 8, 9, 10, 11, 12, 13, 14, 15, 0]
H = [(cycle[i], cycle[i + 1]) for i in range(9)] + [(12, t) for t in (0, 8, 9, 10, 14, 15)]
rows, ny = picture(16, tree, H)
adj = graph(rows, ny)
print("vertices:", len(rows), "+", ny, " f =", f_of(rows, ny), " rho =", rank2(rows))
red = reduce_(adj)
print("reduced:", red is not None and len(red) == len(adj), " connected:", connected(adj))
two = [v for v in adj if len(adj[v]) == 2]
print("vertices with exactly two neighbours:", len(two), two, " two of them adjacent:", any(b in adj[a] for a, b in combinations(two, 2)))
phi = (1 + 5 ** 0.5) / 2
for v in two:
    for p, q in (sorted(adj[v]), sorted(adj[v], reverse=True)):
        g1 = minus(adj, adj[q] | {q}); g2 = minus(adj, adj[p] | {p, q})
        out = []
        for g in (g1, g2):
            r = reduce_(g); rr = None if r is None else rho_adj(without_single_edges(r))
            out.append((abs(f_adj(g)), rho_adj(g), rr))
        assert f_adj(adj) == -f_adj(g1) - f_adj(g2)
        print("  vertex", v, "order", (p, q), ": (|f|, rho, rho after reduction and removal of single edges) of the two terms:", out)
print("2/phi =", 2 / phi, " phi^8 =", phi ** 8)
# planarity of the picture: the union of T and H must be planar; the edges of H join leaves of T, which lie on the
# outer face in the order 0, 8, 9, ..., 15 (the cycle), and all other edges of H start at 12, so they are non-crossing chords of that cycle.
