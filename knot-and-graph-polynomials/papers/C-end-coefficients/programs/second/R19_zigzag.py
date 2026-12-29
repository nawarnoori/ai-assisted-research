"""Result 10: the knots D' of Proposition 9.6 for the graphs Gamma_{g+1}, g = 1..12."""
import sys, time
from R19_lib import *
def T(v):
    L = []
    v = list(v)
    while len(v) > 2:
        a = v.pop(0); c = sorted(v)                       # cyclic order of the remaining corners
        below = [x for x in c if x < a]; above = [x for x in c if x > a]
        L += [(a, below[-1] if below else c[-1]), (a, above[0] if above else c[0])]
    L.append((v[0], v[1])); return L
def gamma(m):
    P = [0]; k = 1
    while len(P) < m: P += [-k, k]; k += 1
    Q = []; k = 0
    while len(Q) < m: Q += [-k - .5, k + .5]; k += 1
    P, Q = [x % m for x in P[:m]], [x % m for x in Q[:m]]
    assert len(set(P)) == len(set(Q)) == m
    return T(P), T(Q)
def chords(m, copies):
    """list of chords (i<j) on 2n points; 'copies' parallel copies of each"""
    X, Y = gamma(m); lines = [(p, q, 0) for p, q in X] + [(p, q, 1) for p, q in Y]
    ends = []                                             # (corner, order at the corner, line, copy)
    for i, (p, q, _) in enumerate(lines):
        for a, b in ((p, q), (q, p)):
            far = (b - a) % m                             # ccw distance to the other corner: nearest ones come last at a
            for c in range(copies): ends.append((a, -far, (c if a < b else -c), i, c))
    ends.sort(); pos = {}
    for k, (_, _, _, i, c) in enumerate(ends): pos.setdefault((i, c), []).append(k)
    return [tuple(pos[i, c]) + (lines[i][2],) for i in range(len(lines)) for c in range(copies)], len(ends)
def alt(x, y): return (x[0] < y[0] < x[1]) != (x[0] < y[1] < x[1])
def diagram(ch, N): return [((i - 1) % N, i, j - 1, j) for i, j, _ in ch]   # label k = piece of the circle after point k
def f(adj, verts):
    memo = {}
    def go(S):
        if not S: return 1
        if S in memo: return memo[S]
        v = max(S, key=lambda x: len(adj[x] & S))
        if not adj[v] & S: r = 0
        else: r = go(S - {v}) - go(S - {v} - adj[v])
        memo[S] = r; return r
    return go(frozenset(verts))
def rank2(rows):
    r = 0; rows = list(rows)
    while rows:
        x = rows.pop()
        if x: r += 1; low = x & -x; rows = [y ^ x if y & low else y for y in rows]
    return r
if __name__ == "__main__":
    F = [0, 1]
    while len(F) < 40: F.append(F[-1] + F[-2])
    ok = True
    for g in range(1, 13):
        t0 = time.time(); m = g + 1
        ch, N = chords(m, 1) ; ch2, N2 = chords(m, 2)
        for c in (ch, ch2):
            for x, y in itertools.combinations(c, 2): assert x[2] != y[2] or not alt(x, y)    # classes are disjoint chords
        adj = {i: frozenset(j for j in range(len(ch)) if j != i and alt(ch[i], ch[j])) for i in range(len(ch))}
        rk = rank2(sum(1 << j for j in adj[i]) for i in adj)
        fG = f(adj, adj)
        D = diagram(ch2, N2); span, hi, lo, B = ends(D); c = len(D); g2 = genus2(D)
        a, b = B.get(c + 2 * sA(D) - 2, 0), B.get(-c - 2 * sB(D) + 2, 0)
        nullB = sum(1 for x in D if False)
        # B-loops: both B-arcs on one circle of the all-B state
        par = {}
        def find(x):
            while par.setdefault(x, x) != x: x = par[x]
            return x
        for x in D: par[find(x[1])] = find(x[2]); par[find(x[3])] = find(x[0])
        bl = sum(find(x[1]) == find(x[3]) for x in D)
        good = (len(ch) == 4 * m - 6 and rk == 2 * g and fG == (-1) ** g * F[g + 1] and c == 8 * g - 4 and connected(D) and sA(D) == 1 and components(D) == 1
                and g2 == 2 * g and a == (-1) ** g * F[g + 1] and b == 1 and bl == 0 and span == c - g and (hi, lo) == (a, b) and sum(B.values()) in (1, -1))
        ok &= good
        print(f"g={g}: Gamma has {len(ch)} vertices, rank/2 {rk//2}, f={fG}; D' has {c} crossings, {components(D)} component, genus {g2//2}, sA={sA(D)}, sB={sB(D)}, B-loops {bl}, "
              f"alpha={a}, beta={b}, span V={span}, c-span={c-span}: {'as claimed' if good else 'DIFFERENT'} ({time.time()-t0:.1f}s)", flush=True)
        if g <= 3: print("    bracket", dict(sorted(B.items())))
    print("ALL AS CLAIMED" if ok else "FAILURE")
