"""The inequality behind Result 9 for graphs: c >= 3P - min(P, nullity of the Laplacian mod 2), c >= 2P. No planarity, no link."""
import itertools, random, collections, sys
def nullity(n, edges):
    rows = [0] * n
    for u, v, m in edges:
        if m & 1: rows[u] ^= 1 << u | 1 << v; rows[v] ^= 1 << u | 1 << v
    r = 0
    for b in range(n):
        for j in range(r, n):
            if rows[j] >> b & 1:
                rows[r], rows[j] = rows[j], rows[r]
                for i in range(n):
                    if i != r and rows[i] >> b & 1: rows[i] ^= rows[r]
                r += 1; break
    return n - r
def test(n, edges):           # terminals 0 and 1; edges (u,v,multiplicity) without the pair (0,1); the dealternator 0-1 is added
    c = sum(m for *_, m in edges); A = {(u, v) for u, v, m in edges}
    P = sum((0, x) in A and (1, x) in A for x in range(2, n)); nu = nullity(n, edges + [(0, 1, 1)])
    return c, P, nu
tight = collections.Counter(); bad = tot = 0
for n, mm in ((3, 5), (4, 4), (5, 2), (6, 1)):
    pairs = [p for p in itertools.combinations(range(n), 2) if p != (0, 1)]
    for ms in itertools.product(range(mm + 1), repeat=len(pairs)):
        ed = [(u, v, m) for (u, v), m in zip(pairs, ms) if m]; c, P, nu = test(n, ed); tot += 1
        bad += c < 3 * P - min(P, nu) or c < 2 * P
        if P and c == 3 * P - min(P, nu): tight[n, P, nu] += 1
print("exhaustive:", tot, "multigraphs, exceptions", bad, "; equality for (points, P, nullity):", dict(tight))
random.seed(5); bad = tot = eq = 0
for _ in range(400000):
    P = random.randint(1, 8); n = 2 + P + random.randint(0, 3); ed = collections.Counter()
    for x in range(2, 2 + P): ed[0, x] += 1; ed[1, x] += 1
    for _ in range(random.randint(0, P + 2)):
        u, v = sorted(random.sample(range(n), 2))
        if (u, v) != (0, 1): ed[u, v] += 1
    c, Q, nu = test(n, [(u, v, m) for (u, v), m in ed.items()]); tot += 1; bad += c < 3 * Q - min(Q, nu) or c < 2 * Q; eq += c == 3 * Q - min(Q, nu)
print("random:", tot, "exceptions", bad, "equality", eq)
