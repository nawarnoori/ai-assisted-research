# Used for: Theorem thm:better and Appendix sec:cases.
# Build and run: see README.md of the folder code.
"""D12: program check of the case analysis for |f| <= a^rho * b^|X| * g^|Y|.

A picture is a tree T (its edges are the class Y) and a graph H on the points of T
(its edges are the class X); x is adjacent to y when y lies on the tree path of x.
For every reduced connected picture produced, every cluster (a point c of T with
exactly one neighbour that is not a leaf) and every edge x of H inside the cluster,
the program finds the case of the proof, forms the terms as induced subgraphs, and checks
  1. the identity f(Gamma) = sum of +-f(term), with f computed independently,
  2. the claimed losses: rank(term) <= rank - i, |X| drops by >= j, |Y| by >= k,
  3. that the claimed losses give a factor <= 1 at the chosen weights,
  4. |f(Gamma)| <= a^rho b^|X| g^|Y| itself.
Run: python3 D12_check.py exhaustive 5        (all pictures with at most 5 points)
     python3 D12_check.py random SEED COUNT   (random pictures, hexagon pairs planted)
     python3 D12_check.py lists FILE...       (rank, class sizes, largest |f|)
"""
import sys, random, itertools
from functools import lru_cache
from fractions import Fraction as Fr

# weights: t = 1/(a b^2 g^2); exact rationals
T_, B_, G_ = Fr(25, 42), Fr(25, 21), Fr(1043, 1000)
A_ = 1 / (T_ * B_**2 * G_**2)

def L(i, j, k):
    return T_**i * B_**(2*i-j) * G_**(2*i-k)

def phi(r, nx, ny):
    return A_**r * B_**nx * G_**ny

# ---------- bipartite graphs: X as tuple of bit masks over Y, ym = mask of Y present ----------
@lru_cache(maxsize=None)
def _f(xs, ym):
    cover = 0
    for m in xs:
        if m == 0: return 0
        cover |= m
    if cover != ym: return 0          # an isolated vertex of Y
    if not xs: return 1
    m = min(xs, key=lambda v: bin(v).count('1'))
    y = m & -m
    rest = tuple(sorted(set(v & ~y for v in xs)))
    cut = tuple(sorted(set(v for v in xs if not v & y)))
    return _f(rest, ym & ~y) - _f(cut, ym & ~y)

def f_of(g):
    X, ym = g
    return _f(tuple(sorted(set(X.values()))), ym)

def f_brute(g):
    """Signed count of independent sets, straight from the definition."""
    X, ym = g
    ys = [y for y in range(ym.bit_length()) if ym >> y & 1]
    ids = list(X)
    tot = 0
    for fm in range(1 << len(ys)):
        F = 0
        for i, y in enumerate(ys):
            if fm >> i & 1: F |= 1 << y
        free = [x for x in ids if not X[x] & F]
        # independent sets with Y-part F: any subset of the free vertices of X
        tot += (-1) ** bin(F).count('1') * (1 if not free else 0)
    return tot

def rank(g):
    X, ym = g
    basis = []
    for v in X.values():
        for b in basis:
            v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)

def sizes(g):
    return len(g[0]), bin(g[1]).count('1')

def NY(g, y):            # neighbours of the vertex y of Y
    return {x for x, m in g[0].items() if m >> y & 1}

def NX(g, x):
    m = g[0][x]
    return {y for y in range(m.bit_length()) if m >> y & 1}

def delete(g, xs=(), ys=()):
    X, ym = g
    kill = 0
    for y in ys: kill |= 1 << y
    xs = set(xs)
    return ({x: m & ~kill for x, m in X.items() if x not in xs}, ym & ~kill)

def del_Ny(g, y):        # delete the closed neighbourhood of y in Y
    return delete(g, NY(g, y), [y])

def del_Nx(g, x):
    return delete(g, [x], NX(g, x))

def is_reduced(g):
    X, ym = g
    ms = list(X.values())
    if any(m == 0 for m in ms): return False
    for i in range(len(ms)):
        for j in range(len(ms)):
            if i != j and ms[i] & ~ms[j] == 0: return False
    ys = [y for y in range(ym.bit_length()) if ym >> y & 1]
    col = {y: frozenset(NY(g, y)) for y in ys}
    for y in ys:
        if not col[y]: return False
        for z in ys:
            if y != z and col[y] <= col[z]: return False
    return True

def connected(g):
    X, ym = g
    if not X: return ym == 0
    ids = list(X)
    seen = {ids[0]}; reach = X[ids[0]]; changed = True
    while changed:
        changed = False
        for x in ids:
            if x not in seen and X[x] & reach:
                seen.add(x); reach |= X[x]; changed = True
    return len(seen) == len(ids) and reach == ym

# ---------- pictures ----------
def graph_of(n, te, he):
    """te: list of tree edges (a,b); he: list of edges of H. Returns the bipartite graph."""
    adj = {v: [] for v in range(n)}
    for i, (a, b) in enumerate(te):
        adj[a].append((b, i)); adj[b].append((a, i))
    pm = {0: 0}; stack = [0]
    while stack:
        v = stack.pop()
        for (u, i) in adj[v]:
            if u not in pm:
                pm[u] = pm[v] ^ (1 << i); stack.append(u)
    assert len(pm) == n
    X = {j: pm[a] ^ pm[b] for j, (a, b) in enumerate(he)}
    return (X, (1 << len(te)) - 1)

def contract(n, te, he, i):
    a, b = te[i]
    ren = {}
    for v in range(n):
        ren[v] = a if v == b else v
    keep = sorted(set(ren.values()))
    idx = {v: k for k, v in enumerate(keep)}
    te2 = [(idx[ren[p]], idx[ren[q]]) for k, (p, q) in enumerate(te) if k != i]
    he2 = [(idx[ren[p]], idx[ren[q]]) for (p, q) in he]
    return n - 1, te2, he2

def reduce_picture(n, te, he):
    """Delete vertices v for which some other vertex w of the same class has N(w) inside N(v).
    Returns None if f = 0 for an obvious reason (isolated vertex)."""
    while True:
        g = graph_of(n, te, he)
        X, ym = g
        if any(m == 0 for m in X.values()): return None
        cols = [frozenset(NY(g, y)) for y in range(len(te))]
        if any(not c for c in cols): return None
        done = True
        ids = list(X)
        for i in ids:
            for j in ids:
                if i != j and X[j] & ~X[i] == 0:      # N(j) inside N(i): delete i
                    he = [e for k, e in enumerate(he) if k != i]; done = False; break
            if not done: break
        if not done: continue
        for y in range(len(te)):
            for z in range(len(te)):
                if y != z and cols[z] <= cols[y]:      # N(z) inside N(y): delete y
                    n, te, he = contract(n, te, he, y); done = False; break
            if not done: break
        if done: return n, te, he

def clusters(n, te, he):
    """Yields (c, w, leaves) with w = index of the tree edge to the neighbour that is not a leaf,
    or w = None if T is a star."""
    adj = {v: [] for v in range(n)}
    for i, (a, b) in enumerate(te):
        adj[a].append((b, i)); adj[b].append((a, i))
    leaf = {v for v in range(n) if len(adj[v]) == 1}
    for c in range(n):
        if len(adj[c]) == n - 1 and n >= 3:
            yield c, None, {u: i for (u, i) in adj[c]}
            return
    for c in range(n):
        non = [(u, i) for (u, i) in adj[c] if u not in leaf]
        lv = {u: i for (u, i) in adj[c] if u in leaf}
        if len(non) == 1 and lv and c not in leaf:
            yield c, non[0][1], lv

class Fail(Exception): pass

def need(cond, msg):
    if not cond: raise Fail(msg)

def case_terms(g, w, Bset, x, ei, ej):
    """The case of the proof for x in B with N(x) = {ei, ej}, tried in this order of (ei, ej).
    Returns (label, [(sign, term, (i, j, k))]) or None if this order is not the one the proof uses."""
    deg = lambda y: len(NY(g, y))
    dx = lambda v: len(NX(g, v))
    di, dj = deg(ei), deg(ej)
    if di >= 3 and dj >= 3:
        bi, bj = NY(g, ei) & Bset, NY(g, ej) & Bset
        if len(bi) == 1:
            need(w is not None, 'S1 in a star')
            ta = delete(del_Ny(g, ej), ys=[w])
            need(f_of(ta) == f_of(del_Ny(g, ej)), 'S1: deleting w changes f')
            tb = del_Ny(delete(g, ys=[ej]), ei)
            return 'S1', [(-1, ta, (1, dj, 2)), (-1, tb, (1, di, 2))]
        if len(bj) == 1: return None
        x2 = min(bi - {x})
        ek = min(NX(g, x2) - {ei})
        t1 = del_Ny(g, ei)
        g2 = del_Ny(delete(g, ys=[ei]), ej)
        need(NX(g2, x2) == {ek}, 'S2: x2 should have the single neighbour ek')
        t2 = del_Ny(g2, ek)
        return 'S2', [(-1, t1, (1, di, 1)), (+1, t2, (2, dj + 1, 3))]
    if di != 2: return None
    u = min(NY(g, ei) - {x})
    if dj >= 3:
        t1 = del_Ny(del_Nx(g, u), ej)
        t2 = del_Nx(delete(g, xs=[u]), x)
        return 'I1', [(+1, t1, (2, 1 + dj, 1 + dx(u))), (-1, t2, (1, 2, 2))]
    u2 = min(NY(g, ej) - {x})
    need(u != u2, 'u = u2')
    if dx(u) == 2:
        y = min(NX(g, u) - {ei})
        t1 = del_Ny(del_Nx(g, x), y)
        t2 = del_Nx(del_Nx(delete(g, xs=[x]), u), u2)
        return 'I2', [(+1, t1, (2, 1 + deg(y), 3)), (+1, t2, (2, 3, 1 + dx(u2)))]
    if dx(u2) == 2: return None
    P, P2 = NX(g, u) - {ei}, NX(g, u2) - {ej}
    k, k2 = len(P), len(P2)
    need(w is not None and w in P and w in P2, 'w not on both paths')
    R = delete(g, xs=[x, u, u2], ys=[ei, ej])
    need(rank(R) <= rank(g) - 2, 'rank of R')
    need(f_of(g) == -f_of(R) + f_of(delete(R, ys=P)) + f_of(delete(R, ys=P2)), 'three-term formula')
    if k >= 3 and k2 >= 3:
        if k < k2: return None
        t1 = del_Ny(del_Nx(g, u), ej)
        t2 = del_Nx(delete(g, xs=[u]), x)
        return 'I3', [(+1, t1, (2, 3, k + 2)), (-1, t2, (1, 2, 2))]
    if k2 != 2: return None                      # the short end must be the one called u2
    Q, Qb = P2, P
    y = min(Q - {w})
    dw, dy = len(NY(R, w)), len(NY(R, y))
    need(dy >= 1, 'dy = 0')
    t1 = delete(R, ys=Qb)
    if dw == 0:
        need(f_of(R) == 0, 'f(R) should vanish')
        return 'I4.0', [(+1, t1, (2, 3, k + 2)), (+1, delete(R, ys=Q), (2, 3, 4))]
    if dy == 1:
        z = min(NY(R, y))
        rw = del_Ny(R, w)
        need(NY(rw, y) == {z}, 'I4.a: y should keep its single neighbour')
        t2 = del_Nx(rw, z)
        t3 = del_Ny(delete(R, ys=[w]), y)
        return 'I4.a', [(+1, t1, (2, 3, k + 2)), (-1, t2, (4, 4 + dw, 3 + dx(z))), (+1, t3, (3, 4, 4))]
    if dw == 1:
        z = min(NY(R, w))
        ry = del_Ny(R, y)
        if z in NY(R, y):                        # then w is isolated in R - N[y]
            need(f_of(ry) == 0, 'I4.b0: f(R - N[y]) should vanish')
            return 'I4.b0', [(+1, t1, (2, 3, k + 2)), (+1, del_Ny(delete(R, ys=[y]), w), (3, 4, 4))]
        need(NY(ry, w) == {z}, 'I4.b: w should keep its single neighbour')
        t2 = del_Nx(ry, z)
        t3 = del_Ny(delete(R, ys=[y]), w)
        return 'I4.b', [(+1, t1, (2, 3, k + 2)), (-1, t2, (4, 4 + dy, 3 + dx(z))), (+1, t3, (3, 4, 4))]
    t2 = del_Ny(R, w)
    t3 = del_Ny(delete(R, ys=[w]), y)
    return 'I4.c', [(+1, t1, (2, 3, k + 2)), (+1, t2, (3, 3 + dw, 3)), (+1, t3, (3, 3 + dy, 4))]

# the losses the proof uses in the worst case of each label (what D12_optimise.py tests)
WORST = {'S1': [(1, 3, 2), (1, 3, 2)], 'S2': [(1, 3, 1), (2, 4, 3)], 'I1': [(2, 4, 3), (1, 2, 2)],
         'I2': [(2, 3, 3), (2, 3, 3)], 'I3': [(2, 3, 5), (1, 2, 2)], 'I4.0': [(2, 3, 4), (2, 3, 4)],
         'I4.a': [(2, 3, 4), (4, 5, 5), (3, 4, 4)], 'I4.b': [(2, 3, 4), (4, 6, 5), (3, 4, 4)], 'I4.b0': [(2, 3, 4), (3, 4, 4)],
         'I4.c': [(2, 3, 4), (3, 5, 3), (3, 5, 4)]}

stats = {}
worst_ratio = [Fr(0), None]
worst_step = {}

def check_picture(n, te, he, brute=False):
    g = graph_of(n, te, he)
    r = rank(g); nx, ny = sizes(g); fg = f_of(g)
    if brute: need(fg == f_brute(g), 'f differs from the definition')
    need(abs(fg) <= phi(r, nx, ny), 'the bound fails: f=%d rank=%d X=%d Y=%d' % (fg, r, nx, ny))
    q = Fr(abs(fg)) / phi(r, nx, ny)
    if q > worst_ratio[0]: worst_ratio[0], worst_ratio[1] = q, (r, nx, ny, fg)
    if not (is_reduced(g) and connected(g)) or (nx, ny) == (1, 1): return
    need(min(bin(m).count('1') for m in g[0].values()) >= 2, 'degree 1 in X')
    found = False
    for c, w, lv in clusters(n, te, he):
        found = True
        inside = set(lv) | {c}
        Bset = {j for j, (p, q2) in enumerate(he) if p in inside and q2 in inside}
        evs = set(lv.values())
        for xb in Bset:
            need(len(NX(g, xb)) == 2 and NX(g, xb) <= evs, 'cluster lemma: x in B')
        for e in evs:
            need(NY(g, e) & Bset, 'cluster lemma: e_i has no neighbour in B')
            if w is not None:
                need(NY(g, e) - Bset <= NY(g, w), 'cluster lemma: outside neighbours cross w')
        need(Bset, 'B empty')
        for xb in Bset:
            e1, e2 = sorted(NX(g, xb))
            got = 0
            for (ei, ej) in ((e1, e2), (e2, e1)):
                res = case_terms(g, w, Bset, xb, ei, ej)
                if res is None: continue
                got += 1
                label, terms = res
                tot = 0; fac = Fr(0); act = Fr(0)
                for sgn, tg, (i, j, k) in terms:
                    ft = f_of(tg)
                    if brute: need(ft == f_brute(tg), 'f of a term differs from the definition')
                    tot += sgn * ft
                    rt = rank(tg); tx, ty = sizes(tg)
                    need(rt <= r - i, '%s: rank loss %d claimed %d' % (label, r - rt, i))
                    need(nx - tx >= j, '%s: X loss %d claimed %d' % (label, nx - tx, j))
                    need(ny - ty >= k, '%s: Y loss %d claimed %d' % (label, ny - ty, k))
                    fac += L(i, j, k)
                    act += phi(rt, tx, ty) / phi(r, nx, ny)
                need(tot == fg, '%s: identity fails' % label)
                need(fac <= 1, '%s: factor %s above 1' % (label, float(fac)))
                # the claimed losses are at least the worst-case losses of the label, term by term
                for (sgn, tg, (i, j, k)), (i0, j0, k0) in zip(terms, WORST[label]):
                    need(i >= i0 and j >= j0 and k >= k0, '%s: claimed loss below the worst case' % label)
                need(act <= 1, '%s: actual weights above 1' % label)
                stats[label] = stats.get(label, 0) + 1
                if fac > worst_step.get(label, 0): worst_step[label] = fac
            need(got >= 1, 'no case applies')
    need(found, 'no cluster')
    stats['pictures'] = stats.get('pictures', 0) + 1

def random_tree(n, rng):
    return [(v, rng.randrange(v)) for v in range(1, n)]

def random_picture(rng):
    n = rng.randint(3, 8)
    te = random_tree(n, rng)
    he = []
    for _ in range(rng.randint(0, 2 * n)):
        a, b = rng.sample(range(n), 2)
        he.append((a, b))
    for _ in range(rng.choice([0, 1, 1, 2, 2, 3])):      # plant pairs of leaves with a hexagon-like chain
        c = rng.randrange(n)
        p, q = n, n + 1
        te += [(p, c), (q, c)]
        n += 2
        s, s2 = rng.randrange(n - 2), rng.randrange(n - 2)
        if rng.random() < 0.4: s2 = s
        he += [(p, q), (p, s), (q, s2)]
    return n, te, he

def main():
    mode = sys.argv[1]
    if mode == 'exhaustive':
        nmax = int(sys.argv[2])
        for n in range(2, nmax + 1):
            pairs = list(itertools.combinations(range(n), 2))
            for pr in itertools.product(*[range(v) for v in range(1, n)]):
                te = [(v, pr[v - 1]) for v in range(1, n)]
                for hm in range(1, 1 << len(pairs)):
                    he = [pairs[i] for i in range(len(pairs)) if hm >> i & 1]
                    check_picture(n, te, he, brute=(n <= 4))
            print('points', n, 'done', flush=True)
    elif mode == 'random':
        rng = random.Random(int(sys.argv[2])); cnt = int(sys.argv[3])
        made = 0
        while made < cnt:
            pic = random_picture(rng)
            if len(pic[1]) > 15: continue
            check_picture(*pic)                 # the bound for the picture as generated
            if _f.cache_info().currsize > 300000: _f.cache_clear()
            red = reduce_picture(*pic)
            if red is None: continue
            g = graph_of(*red)
            if not connected(g) or sizes(g) == (1, 1) or not g[0]: continue
            check_picture(*red, brute=(len(red[1]) <= 9 and made % 50 == 0))
            made += 1
            if _f.cache_info().currsize > 300000: _f.cache_clear()
    elif mode == 'lists':
        worst = (Fr(0), None)
        for fn in sys.argv[2:]:
            for line in open(fn):
                p = line.split()
                if len(p) != 4 or not p[0].isdigit(): continue
                r, s1, s2, v = map(int, p)
                for (nx, ny) in ((s1, s2), (s2, s1)):
                    q = Fr(v) / phi(r, nx, ny)
                    need(q <= 1, 'list entry violates the bound: %s' % line)
                    if q > worst[0]: worst = (q, (r, nx, ny, v))
        print('lists: no violation; largest |f|/bound = %.4f at (rank, |X|, |Y|, |f|) = %s' % (float(worst[0]), worst[1]))
        return
    print('weights: t = %s, b = %s, g = %s, a = %.6f, rate 1/t = %.6f' % (T_, B_, G_, float(A_), float(1 / T_)))
    print('reduced connected pictures checked:', stats.pop('pictures', 0))
    for k in sorted(stats):
        print('  case %-5s %8d times, largest factor from the claimed losses %.6f' % (k, stats[k], float(worst_step[k])))
    print('largest |f|/bound = %.4f at (rank, |X|, |Y|, f) = %s' % (float(worst_ratio[0]), worst_ratio[1]))

if __name__ == '__main__':
    try:
        main()
    except Fail as e:
        print('FAILURE:', e); sys.exit(1)
