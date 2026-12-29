"""Do the printed conditions (1)-(5) and (S.1) of the supplement determine L(r)? Looks for sets X which satisfy all of them,
but have x, x' with N(x) inside N(x'). Exhaustive over plane systems of n chords and all non-crossing sets of pairs of arcs."""
import itertools, sys
def systems(p):
    if not p: yield []; return
    for k in range(1, len(p), 2):
        for a in systems(p[1:k]):
            for b in systems(p[k+1:]): yield [(p[0], p[k])] + a + b
def run(n):
    seen = {}
    for Y in systems(list(range(2 * n))):
        key = min(tuple(sorted(tuple(sorted((s * x + t) % (2 * n) for x in y)) for y in Y)) for s in (1, -1) for t in range(2 * n))
        seen.setdefault(key, Y)
    res = {}; ex = {}
    for Y in seen.values():
        side = [0] * (2 * n)                      # arc i lies before end i
        for j, (a, b) in enumerate(Y):
            for i in range(a + 1, b + 1): side[i] |= 1 << j
        P = [(a, b, side[a] ^ side[b]) for a in range(2 * n) for b in range(a + 1, 2 * n) if bin(side[a] ^ side[b]).count('1') >= 2]
        pts = sorted(set(side)); assert len(pts) == n + 1
        def rec(i, X):
            if i == len(P): check(X); return
            rec(i + 1, X)
            a, b, N = P[i]
            for c, d, M in X:
                if N == M or a < c < b < d or c < a < d < b: return
            rec(i + 1, X + [P[i]])
        def check(X):
            if len(X) < n: return
            nb = [frozenset(k for k, x in enumerate(X) if x[2] >> j & 1) for j in range(n)]
            if any(len(s) < 2 for s in nb) or any(nb[i] <= nb[j] for i in range(n) for j in range(n) if i != j): return
            comp = {p: p for p in pts}
            def f(p):
                while comp[p] != p: p = comp[p]
                return p
            for a, b, _ in X: comp[f(side[a])] = f(side[b])
            r = n + 1 - len({f(p) for p in pts})
            nest = any(x[2] & y[2] == x[2] for x in X for y in X if x is not y)
            c = res.setdefault(r, [0, 0]); c[nest] += 1
            if nest: ex.setdefault(r, (Y, [(x[0], x[1]) for x in X], [[j for j in range(n) if x[2] >> j & 1] for x in X]))
        rec(0, [])
    print('n =', n, {r: 'without nested pair %d, with nested pair %d' % tuple(v) for r, v in sorted(res.items())}, flush=True)
    for r, e in ex.items(): print('   example, r =', r, 'chords', e[0], 'X (pairs of arcs)', e[1], 'neighbours', e[2])
for n in range(2, int(sys.argv[1]) + 1): run(n)
