"""Exact Jones polynomials of closed diagrams, the number d, and the coefficients at t = -1.

This library is used by verify.py and by the other Python programs of this folder. It needs numpy.

A diagram is a word on n strands, read from top to bottom, closed up like a braid.
Letters are integers: +i is the crossing sigma_i, -i its inverse, and ('e', i) is the
"turn-back" tangle e_i (a cap joining strands i and i+1 followed by a cup).  Words with
turn-backs are not braids, so their crossings can have anti-parallel strands.

The Kauffman bracket is computed in the Temperley-Lieb algebra with
<sigma_i> = A*1 + (1/A)*e_i and loop value -A^2 - A^-2.  The Jones polynomial is
V = (-A^3)^(-writhe) * <D>, written in s = t^(1/2) = A^-2.
"""
from math import comb
import numpy as np

# ---------- Temperley-Lieb basis ----------
_cache = {}

def _matchings(points):
    """All non-crossing perfect matchings of a list of points on a circle."""
    if not points:
        yield {}
        return
    first = points[0]
    for j in range(1, len(points), 2):
        for inner in _matchings(points[1:j]):
            for outer in _matchings(points[j + 1:]):
                m = dict(inner); m.update(outer)
                m[first] = points[j]; m[points[j]] = first
                yield m

def tl_tables(n):
    """Basis of TL_n and, for each i, the result of multiplying a basis diagram by e_i below it.

    Points: top i is number i, bottom i is number n + i.  Returns (basis, target, loop, trace_loops)."""
    if n in _cache:
        return _cache[n]
    circle = list(range(n)) + [n + i for i in range(n - 1, -1, -1)]
    basis = [tuple(m[p] for p in range(2 * n)) for m in _matchings(circle)]
    index = {b: k for k, b in enumerate(basis)}
    target = np.zeros((n - 1, len(basis)), dtype=np.int64)
    loop = np.zeros((n - 1, len(basis)), dtype=bool)
    for k, b in enumerate(basis):
        for i in range(n - 1):
            p, q = b[n + i], b[n + i + 1]
            if p == n + i + 1:
                target[i, k] = k; loop[i, k] = True
            else:
                c = list(b)
                c[p] = q; c[q] = p
                c[n + i] = n + i + 1; c[n + i + 1] = n + i
                target[i, k] = index[tuple(c)]
    # closure: join top i with bottom i and count the loops
    tr = []
    for b in basis:
        seen = set(); loops = 0
        for start in range(2 * n):
            if start in seen:
                continue
            loops += 1
            p = start
            while p not in seen:
                seen.add(p)
                q = b[p]; seen.add(q)          # follow the diagram arc
                p = q - n if q >= n else q + n  # follow the closing arc
        tr.append(loops)
    _cache[n] = (basis, target, loop, tr)
    return _cache[n]

def bracket(n, word, exact=True):
    """Kauffman bracket of the closure, normalised to 1 on the unknot diagram.

    Returns a dict {exponent of A: coefficient}."""
    basis, target, loop, tr = tl_tables(n)
    M = 3 * len(word) + 2 * n + 8
    width = 2 * M + 1
    dt = object if exact else np.int64
    X = np.zeros((len(basis), width), dtype=dt)
    ident = basis.index(tuple([n + i for i in range(n)] + list(range(n))))
    X[ident, M] = 1

    def shift(P, k):
        Q = np.zeros_like(P)
        if k > 0:
            Q[:, k:] = P[:, :-k]
        elif k < 0:
            Q[:, :k] = P[:, -k:]
        else:
            Q[:] = P
        return Q

    def times_e(P, i):
        Pl = P.copy()
        rows = loop[i]
        if rows.any():
            Pl[rows] = -shift(P[rows], 2) - shift(P[rows], -2)
        Y = np.zeros_like(P)
        if exact:
            for k in range(len(basis)):
                Y[target[i, k]] += Pl[k]
        else:
            np.add.at(Y, target[i], Pl)
        return Y

    for g in word:
        if isinstance(g, tuple):
            X = times_e(X, g[1] - 1)
        else:
            i = abs(g) - 1
            E = times_e(X, i)
            X = shift(X, 1) + shift(E, -1) if g > 0 else shift(X, -1) + shift(E, 1)
        assert not X[:, :3].any() and not X[:, -3:].any()
        if not exact:
            assert np.abs(X).max() < 2 ** 60, 'possible overflow'
    # closure: a basis diagram whose closure has L loops contributes (loop value)^(L-1)
    dpow = {0: {0: 1}}
    for L in range(1, n + 1):
        cur = {}
        for e, c in dpow[L - 1].items():
            cur[e + 2] = cur.get(e + 2, 0) - c
            cur[e - 2] = cur.get(e - 2, 0) - c
        dpow[L] = cur
    tr_arr = np.array(tr)
    out = {}
    for L in set(tr):
        vec = X[tr_arr == L].astype(object).sum(axis=0)
        for j in np.nonzero(vec)[0]:
            a = int(vec[j])
            for e, c in dpow[L - 1].items():
                out[int(j) - M + e] = out.get(int(j) - M + e, 0) + a * c
    return {e: c for e, c in out.items() if c}

# ---------- components and writhe ----------
def trace(n, word):
    """Components and writhe of the closed diagram (any orientation of each component).

    Returns (number of components, writhe, list of 'parallel'/'anti' for each crossing letter)."""
    Lw = len(word)
    if Lw == 0:
        return n, 0, []
    # node (j, p): the point at height j (above letter j) in position p; height Lw is height 0.
    nb = {}
    def link(a, b):
        nb.setdefault(a, []).append(b); nb.setdefault(b, []).append(a)
    for j, g in enumerate(word):
        j2 = (j + 1) % Lw
        if isinstance(g, tuple):
            i = g[1] - 1
            link(('t', j, i), ('t', j, i + 1))
            link(('b', j, i), ('b', j, i + 1))
            moved = (i, i + 1)
        else:
            i = abs(g) - 1
            link(('t', j, i), ('b', j, i + 1))
            link(('t', j, i + 1), ('b', j, i))
            moved = (i, i + 1)
        for p in range(n):
            if p not in moved:
                link(('t', j, p), ('b', j, p))
            link(('b', j, p), ('t', j2, p))
    comps = 0
    order = {}
    for start in nb:
        if start in order:
            continue
        comps += 1
        prev, cur, step = None, start, 0
        while cur not in order:
            order[cur] = (comps, step); step += 1
            a, b = nb[cur]
            nxt = a if a != prev else b
            if a == b:
                nxt = a
            prev, cur = cur, nxt
    writhe = 0; kinds = []
    sizes = {}
    for c, s in order.values():
        sizes[c] = sizes.get(c, 0) + 1
    for j, g in enumerate(word):
        if isinstance(g, tuple):
            continue
        i = abs(g) - 1
        t1, b1 = ('t', j, i), ('b', j, i + 1)
        t2, b2 = ('t', j, i + 1), ('b', j, i)
        d1 = (order[b1][1] - order[t1][1]) % sizes[order[t1][0]] == 1
        d2 = (order[b2][1] - order[t2][1]) % sizes[order[t2][0]] == 1
        sign = 1 if g > 0 else -1
        if d1 == d2:
            writhe += sign; kinds.append('parallel')
        else:
            writhe -= sign; kinds.append('anti')
    return comps, writhe, kinds

# ---------- Jones polynomial and the quantities of the paper ----------
def jones(n, word, exact=True):
    """Returns (components, {exponent of s: coefficient}) with s = t^(1/2)."""
    comps, w, _ = trace(n, word)
    br = bracket(n, word, exact)
    V = {}
    for e, c in br.items():
        ea = e - 3 * w
        assert ea % 2 == 0, "odd power of A in V"
        V[-ea // 2] = c * (-1) ** (w % 2)
    exps = set(e % 2 for e in V)
    assert exps == {(comps - 1) % 2}, "V is not s^(c-1) times a polynomial in t"
    return comps, V

def taylor(V):
    """W = s^(-m) V as a polynomial in t (m = lowest power of s), expanded in x = t + 1.  Returns (m, [c_0, c_1, ...])."""
    m = min(V)
    w = {}
    for e, c in V.items():
        w[(e - m) // 2] = c
    deg = max(w)
    c = [0] * (deg + 1)
    for j, a in w.items():
        for i in range(j + 1):
            c[i] += a * comb(j, i) * (-1) ** (j - i)
    return m, c

def v3(a):
    if a == 0:
        return 10 ** 6
    k = 0
    while a % 3 == 0:
        a //= 3; k += 1
    return k

def order_k(c):
    for j, a in enumerate(c):
        if a % 3:
            return j
    return None

def in_J(c, m):
    return all(j + 2 * v3(a) >= m for j, a in enumerate(c))

def weight(c):
    """The largest m with V in J_m."""
    return min(j + 2 * v3(a) for j, a in enumerate(c))

def symbol(c, d, normalise=True):
    """(c_d, c_(d-2)/3, c_(d-4)/9, ...) modulo 3; requires V in J_d."""
    assert in_J(c, d)
    out = []
    i = 0
    while d - 2 * i >= 0:
        j = d - 2 * i
        a = c[j] if j < len(c) else 0
        out.append((a // 3 ** i) % 3)
        i += 1
    if normalise:
        f = next((x for x in out if x), 0)
        out = [(x * f) % 3 for x in out]
    return tuple(out)

def lm_rank(V):
    """d from Lickorish-Millett: |W(zeta_6)|^2 = 3^d.  W(zeta) = a + b*zeta with zeta^2 = zeta - 1."""
    m = min(V)
    pa, pb = 1, 0            # zeta^0
    a = b = 0
    w = {(e - m) // 2: c for e, c in V.items()}
    for j in range(max(w) + 1):
        if j in w:
            a += w[j] * pa; b += w[j] * pb
        pa, pb = -pb, pa + pb   # multiply by zeta
    N = a * a + a * b + b * b
    d = 0
    while N % 3 == 0 and N > 0:
        N //= 3; d += 1
    assert N == 1, "norm at zeta_6 is not a power of 3"
    return d

def colour_rank(n, word):
    """d = (dimension of the space of Fox 3-colourings) - 1, from the diagram directly."""
    Lw = len(word)
    if Lw == 0:
        return n - 1
    nv = n * Lw
    rows = []
    def var(j, p):
        return (j % Lw) * n + p
    for j, g in enumerate(word):
        if isinstance(g, tuple):
            i = g[1] - 1
            rows.append({var(j, i): 1, var(j, i + 1): 2})
            rows.append({var(j + 1, i): 1, var(j + 1, i + 1): 2})
            moved = (i, i + 1)
        else:
            i = abs(g) - 1
            if g > 0:   # strand from top-left passes over
                rows.append({var(j + 1, i + 1): 1, var(j, i): 2})
                rows.append({var(j + 1, i): 1, var(j, i): 1, var(j, i + 1): 1})   # a' = 2*over - a  <=>  a' + over + a = 0 (mod 3)
            else:       # strand from top-right passes over
                rows.append({var(j + 1, i): 1, var(j, i + 1): 2})
                rows.append({var(j + 1, i + 1): 1, var(j, i + 1): 1, var(j, i): 1})
            moved = (i, i + 1)
        for p in range(n):
            if p not in moved:
                rows.append({var(j + 1, p): 1, var(j, p): 2})
    Mx = np.zeros((len(rows), nv), dtype=np.int8)
    for r, row in enumerate(rows):
        for v, a in row.items():
            Mx[r, v] = (Mx[r, v] + a) % 3
    rank = 0
    for col in range(nv):
        piv = None
        for r in range(rank, Mx.shape[0]):
            if Mx[r, col]:
                piv = r; break
        if piv is None:
            continue
        if piv != rank:
            Mx[[rank, piv]] = Mx[[piv, rank]]
        if Mx[rank, col] == 2:
            Mx[rank] = (Mx[rank] * 2) % 3
        f = Mx[:, col].copy(); f[rank] = 0
        nzr = np.nonzero(f)[0]
        if len(nzr):
            Mx[nzr] = (Mx[nzr] - np.outer(f[nzr], Mx[rank])) % 3
        rank += 1
    return nv - rank - 1

def analyse(n, word, exact=True, colour=True):
    comps, V = jones(n, word, exact)
    m, c = taylor(V)
    d_lm = lm_rank(V)
    if colour:
        d = colour_rank(n, word)
        assert d == d_lm, ("colouring rank and Lickorish-Millett rank differ", d, d_lm)
    else:
        d = d_lm
    wt = weight(c)
    return dict(comps=comps, V=V, m=m, c=c, d=d, k=order_k(c), weight=wt,
                symbol=symbol(c, d) if wt >= d else None)

def poly_string(V):
    """V as a string in t (exponents may be half-integers)."""
    out = []
    for e in sorted(V):
        ex = str(e // 2) if e % 2 == 0 else "%d/2" % e
        out.append("%+d t^(%s)" % (V[e], ex))
    return " ".join(out)

def double(word):
    """2-parallel of a braid word: strand i becomes strands 2i-1 and 2i (blackboard framing)."""
    out = []
    for g in word:
        i = abs(g); s = 1 if g > 0 else -1
        out += [s * (2 * i), s * (2 * i - 1), s * (2 * i + 1), s * (2 * i)]
    return out
