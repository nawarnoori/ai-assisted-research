"""Exact link invariants of closed braids, written from scratch (standard library only).
A braid word is a list of nonzero integers: i means sigma_i (a positive crossing), -i its inverse.
Laurent polynomials are dictionaries exponent -> integer.
Jones polynomial: V = (-A^3)^(-writhe) <D>, <circle> = 1, t = A^(-4), written in q = t^(1/2) = A^(-2).
So V(unknot) = 1, V(two split circles) = -q - 1/q, and V(closure of sigma_1^3) = t + t^3 - t^4.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd

def padd(a, b):
    r = dict(a)
    for e, c in b.items():
        r[e] = r.get(e, 0) + c
        if r[e] == 0: del r[e]
    return r
def pmul(a, b):
    r = {}
    for e, c in a.items():
        for f, d in b.items(): r[e+f] = r.get(e+f, 0) + c*d
    return {e: c for e, c in r.items() if c}
def pshift(a, k, s=1): return {e+k: s*c for e, c in a.items()}

def apply_e(m, i, n):
    """Stack the cup-cap e_i under the planar matching m of points 0..n-1 (top), n..2n-1 (bottom).
    Returns the new matching and the number of closed circles (0 or 1)."""
    a, b = n+i-1, n+i
    m = list(m)
    if m[a] == b: return tuple(m), 1
    x, y = m[a], m[b]
    m[x], m[y] = y, x
    m[a], m[b] = b, a
    return tuple(m), 0
def loops(m, n):
    """Number of circles when top point k is joined to bottom point k for every k."""
    seen, c = set(), 0
    for s in range(2*n):
        if s in seen: continue
        c += 1; x = s
        while x not in seen:
            seen.add(x); y = m[x]; seen.add(y); x = (y+n) % (2*n)
    return c
D = {2: -1, -2: -1}
def jones(word, n):
    """V as a Laurent polynomial in q = t^(1/2)."""
    st = {tuple(list(range(n, 2*n))+list(range(n))): {0: 1}}
    for g in word:
        s = 1 if g > 0 else -1
        new = {}
        for m, p in st.items():
            new[m] = padd(new.get(m, {}), pshift(p, s))
            m2, c = apply_e(m, abs(g), n)
            p2 = pshift(p, -s)
            if c: p2 = pmul(p2, D)
            new[m2] = padd(new.get(m2, {}), p2)
        st = {m: p for m, p in new.items() if p}
    tot = {}
    for m, p in st.items():
        for _ in range(loops(m, n)-1): p = pmul(p, D)
        tot = padd(tot, p)
    w = sum(1 if g > 0 else -1 for g in word)
    tot = pshift(tot, -3*w, (-1)**(w % 2))
    assert all(e % 2 == 0 for e in tot)
    return {-e//2: c for e, c in tot.items()}

def order_and_quotient(v):
    """Multiplicity k of t+1 = q^2+1 in v, and v/(q^2+1)^k."""
    k = 0
    while True:
        r, quo = dict(v), {}
        while r:
            e = min(r); c = r[e]
            if e + 2 > max(v): break
            quo[e] = c
            r = padd(r, {e: -c, e+2: -c})
        if r or not v: return k, v
        k, v = k+1, quo
def at_i(v):
    """Value at q = i, as (real part, imaginary part)."""
    z = [0, 0, 0, 0]
    for e, c in v.items(): z[e % 4] += c
    return z[0]-z[2], z[1]-z[3]
def show(v, var='q'): return ' '.join(f'{v[e]:+d}*{var}^{e}' for e in sorted(v)) or '0'

def components(word, n):
    """comp[k] = component number of the strand at top position k; also the strand at each crossing."""
    pos = list(range(n))
    for g in word: i = abs(g)-1; pos[i], pos[i+1] = pos[i+1], pos[i]
    # pos[j] = top position of the strand that ends at j; it goes on at top position j
    nxt = {pos[j]: j for j in range(n)}
    comp, c = [None]*n, 0
    for s in range(n):
        if comp[s] is None:
            x = s
            while comp[x] is None: comp[x] = c; x = nxt[x]
            c += 1
    return comp, c
def linking(word, n):
    comp, c = components(word, n)
    M = [[0]*c for _ in range(c)]; pos = comp[:]
    for g in word:
        i = abs(g)-1; a, b = pos[i], pos[i+1]
        if a != b: M[a][b] += (1 if g > 0 else -1); M[b][a] = M[a][b]
        pos[i], pos[i+1] = b, a
    return [[x//2 for x in r] for r in M]
def sublink(word, n, keep):
    """Braid word of the sublink formed by the components in keep."""
    comp, _ = components(word, n)
    pos, out = comp[:], []
    for g in word:
        i = abs(g)-1; a, b = pos[i], pos[i+1]
        if a in keep and b in keep:
            j = sum(1 for x in pos[:i] if x in keep)+1
            out.append(j if g > 0 else -j)
        pos[i], pos[i+1] = b, a
    return out, sum(1 for x in comp if x in keep)

def colouring_matrix(word, n):
    """Presentation matrix of Z + H_1(double branched cover): arcs are generators, and at each
    crossing 2*over = under_in + under_out."""
    cur = list(range(n)); N = n; rows = []
    for g in word:
        i = abs(g)-1; a, b = cur[i], cur[i+1]
        over, under = (a, b) if g > 0 else (b, a)
        new = N; N += 1
        rows.append({over: 2, under: -1, new: -1})
        if g > 0: cur[i], cur[i+1] = new, a
        else: cur[i], cur[i+1] = b, new
    for k in range(n): rows.append({k: 1, cur[k]: -1} if cur[k] != k else {})
    return [[r.get(j, 0) for j in range(N)] for r in rows]
def smith(M):
    M = [r[:] for r in M]; d = []
    while M and M[0]:
        best = None
        for i, r in enumerate(M):
            for j, x in enumerate(r):
                if x and (best is None or abs(x) < best[0]): best = (abs(x), i, j)
        if not best: break
        _, i, j = best; p = M[i][j]; clean = True
        for k in range(len(M)):
            if k != i and M[k][j]:
                f = M[k][j]//p; M[k] = [x-f*y for x, y in zip(M[k], M[i])]
                clean &= M[k][j] == 0
        for l in range(len(M[0])):
            if l != j and M[i][l]:
                f = M[i][l]//p
                for r in M: r[l] -= f*r[j]
                clean &= M[i][l] == 0
        if clean:
            bad = [k for k in range(len(M)) if k != i and any(x % p for x in M[k])]
            if bad: M[i] = [x+y for x, y in zip(M[i], M[bad[0]])]; continue
            d.append(abs(p)); M = [r[:j]+r[j+1:] for k, r in enumerate(M) if k != i]
    return d
def homology(word, n):
    """(nullity, torsion coefficients) of H_1 of the double branched cover."""
    M = colouring_matrix(word, n); d = smith(M)
    return len(M[0])-len(d)-1, [x for x in d if x > 1]

def seifert(word, n):
    """Seifert matrix of the surface made of n discs and one half-twisted band for each crossing.
    Generators: pairs of consecutive bands in the same column."""
    gens = []
    for c in range(1, n):
        idx = [k for k, g in enumerate(word) if abs(g) == c]
        if not idx: raise ValueError('split diagram')
        gens += [(c, a, b) for a, b in zip(idx, idx[1:])]
    s = [1 if g > 0 else -1 for g in word]; N = len(gens)
    V = [[0]*N for _ in range(N)]
    for x, (c, a, b) in enumerate(gens):
        V[x][x] = -(s[a]+s[b])//2
        for y, (d, e, f) in enumerate(gens):
            if d == c and e == b:
                if s[b] > 0: V[x][y] = 1
                else: V[y][x] = -1
            if d == c+1:
                if a < e < b < f: V[x][y] = -1
                elif e < a < f < b: V[x][y] = 1
    return V
def signature_nullity(word, n):
    V = seifert(word, n); N = len(V)
    M = [[Fraction(V[i][j]+V[j][i]) for j in range(N)] for i in range(N)]
    sig = rank = 0
    while M:
        k = next((i for i in range(len(M)) if M[i][i]), None)
        if k is None:
            pr = next(((i, j) for i in range(len(M)) for j in range(i) if M[i][j]), None)
            if pr is None: break
            i, j = pr
            M[i] = [x+y for x, y in zip(M[i], M[j])]
            for r in M: r[i] += r[j]
            continue
        p = M[k][k]; sig += 1 if p > 0 else -1; rank += 1
        M = [[M[i][j]-M[i][k]*M[k][j]/p for j in range(len(M)) if j != k] for i in range(len(M)) if i != k]
    return sig, N-rank
