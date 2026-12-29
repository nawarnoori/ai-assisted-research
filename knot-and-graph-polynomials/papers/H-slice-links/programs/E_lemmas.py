#!/usr/bin/env python3
"""Exact checks of three calculations that are printed in version e of paper G. usage: python3 E_lemmas.py [seed]
(1) Lemma 11.1, i = 1: every line of the calculation by hand, in the Grassmann algebra over Z with the generators a, b, c, d.
(2) Section 10.2: the formulas for the conjugation of a_i, a_(i+1), c_i, c_(i+1) by S_i, before the limit t -> -1.
(3) Lemma 2.2: Q(kappa,kappa';y,f_0) = 0 and Q(alt,kappa;y,y') = 0 for invariant forms and fixed vectors, for even and odd n,
    and the equation for each single crossing on which the proof rests."""
import random, sys
from fractions import Fraction as F
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

# ---------- (1): an element is a dictionary from the bit mask of a monomial (order a, b, c, d) to its coefficient
class El(dict):
    def __mul__(x, y):
        if isinstance(y, int): return El({m: v * y for m, v in x.items() if v * y})
        r = El()
        for m, v in x.items():
            for k, w in y.items():
                if m & k: continue
                swaps = sum(bin((m >> (i + 1))).count('1') for i in range(4) if k >> i & 1)
                r[m | k] = r.get(m | k, 0) + (-1) ** swaps * v * w
        return El({m: v for m, v in r.items() if v})
    __rmul__ = lambda x, y: x * y
    def __add__(x, y):
        r = El(x)
        for m, v in y.items(): r[m] = r.get(m, 0) + v
        return El({m: v for m, v in r.items() if v})
    def __sub__(x, y): return x + y * (-1)
one = El({0: 1}); a, b, c, d = (El({1 << i: 1}) for i in range(4))
A1, A2, C1, C2 = a, b - 2 * a, 2 * c - d, c
X = (2 * A1 + A2) * C2; Y = A1 * C1 - 2 * (A1 * C2)
ok = X == b * c and Y == a * d * (-1)
tA1, tA2 = (2 * A1 + A2) * (one + Y), A1 * (one + X) * (-1)
tC1, tC2 = C2 * (one - Y), (2 * C2 - C1) * (one - X)
ta, tb, tc, td = tA1, 2 * tA1 + tA2, tC2, 2 * tC2 - tC1
ok &= ta == b * (one - a * d) and tb == 2 * b * (one - a * d) - a * (one + b * c)
ok &= tC1 == c * (one + a * d) and tc == d * (one - b * c) and td == 2 * d * (one - b * c) - c * (one + a * d)
xi1, eta1, xi2, eta2 = 2 * c - d, a, c * (one + a * d), b * (one - a * d)
ok &= (xi2, eta2) == (tC1, tA1)
left_xi, left_eta = tc * (one + ta * td), tb * (one - ta * td)
ok &= ta * td == b * c * (-1) + 2 * (b * d)
ok &= left_xi == d + 2 * (b * d * c) and left_eta == 2 * b - a - 2 * (a * b * c) + 4 * (a * b * d)
u1, u2 = one - xi1 * eta1, one - xi2 * eta2
ok &= u1 == one + 2 * (a * c) - a * d and u2 == one + b * c
g = u2 * u1 + xi2 * eta1 - eta2 * xi1
ok &= g == one + a * c - a * d - b * c + b * d + b * a * d * c
ok &= g * xi2 == c + b * d * c and g * eta2 == b - a * b * c + 2 * (a * b * d)
ok &= 2 * (g * xi2) - xi1 == left_xi and 2 * (g * eta2) - eta1 == left_eta and 2 * (g * u2) - u1 == one - left_xi * left_eta
print('(1) Lemma 11.1, i = 1, the calculation by hand:', 'ok' if ok else 'FAIL')

# ---------- (2): matrices on the exterior algebra of the span of e_1, e_2, with the basis 1, e_1, e_2, e_1 e_2
def mul(*M):
    r = M[0]
    for N in M[1:]: r = [[sum(r[i][k] * N[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    return r
def lin(*p): return [[sum(z * M[i][j] for z, M in p) for j in range(4)] for i in range(4)]
a1 = [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1, 0]]; a2 = [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, -1, 0, 0]]
c1, c2 = ([list(r) for r in zip(*M)] for M in (a1, a2))
ok = True
for t in [F(k) for k in (1, 2, 3, 4, 5, 6, 7, 8, 9)]:      # after multiplication by t^2 all entries are polynomials in t of degree at most 5
    x = t + 1
    S = [[1, 0, 0, 0], [0, 1 - t, -1, 0], [0, -t, 0, 0], [0, 0, 0, 1]]; T = [[1, 0, 0, 0], [0, 0, -1 / t, 0], [0, -1, 1 - 1 / t, 0], [0, 0, 0, 1]]
    ok &= mul(S, T) == [[int(i == j) for j in range(4)] for i in range(4)]
    f = lambda M: mul(S, M, T)
    ok &= f(a1) == lin((1 - t, a1), (-t, a2), (-x, mul(a1, a2, c1)), (x * (t - 1) / t, mul(a1, a2, c2)))
    ok &= f(a2) == lin((-1, a1), (x / t, mul(a1, a2, c2)))
    ok &= f(c1) == lin((-1 / t, c2), (x / t, mul(a1, c1, c2)))
    ok &= f(c2) == lin((-1, c1), (1 - 1 / t, c2), (x * (1 - t) / t, mul(a1, c1, c2)), (-x, mul(a2, c1, c2)))
print('(2) Section 10.2, the conjugation by S_i:', 'ok' if ok else 'FAIL')

# ---------- (3)
def kernel(M, n):
    M = [[F(z) for z in r] for r in M]; piv = []; r = 0
    for k in range(n):
        p = next((i for i in range(r, len(M)) if M[i][k]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; M[r] = [z / M[r][k] for z in M[r]]
        for i in range(len(M)):
            if i != r and M[i][k]: M[i] = [u - M[i][k] * v for u, v in zip(M[i], M[r])]
        piv.append(k); r += 1
    out = []
    for k in range(n):
        if k not in piv:
            v = [F(0)] * n; v[k] = F(1)
            for i, p in enumerate(piv): v[p] = -M[i][k]
            out.append(v)
    return out
def step(y, k, g):
    """the vector and the form (y, k) after the letter g"""
    i = abs(g) - 1; y, k = y[:], k[:]; p, q, u, v = y[i], y[i + 1], k[i], k[i + 1]
    if g > 0: y[i], y[i + 1], k[i], k[i + 1] = q, 2 * q - p, 2 * u + v, -u
    else: y[i], y[i + 1], k[i], k[i + 1] = 2 * p - q, p, -v, u + 2 * v
    return y, k
def E1(k, l, y): n = len(y); return sum((k[p] * l[q] - k[q] * l[p]) * y[q] for p in range(n) for q in range(p + 1, n))
def E2(k, y, z): n = len(y); return sum(k[p] * (-1) ** q * (y[p] * z[q] - y[q] * z[p]) for p in range(n) for q in range(p + 1, n))
ok = True; count = {}; controls = 0
while sum(count.values()) < 200:
    n = random.randint(2, 7); w = [random.choice((1, -1)) * random.randint(1, n - 1) for _ in range(random.randint(1, 16))]
    if random.random() < .6:                       # insert powers of full twists on some strands, so that Q is often not 0
        for _ in range(random.randint(1, 2)):
            k = random.randint(2, n); o = random.randint(0, n - k); e = random.choice((1, -1))
            m = random.randint(0, len(w)); w[m:m] = [e * (o + i) for i in range(1, k)] * (k if k % 2 == 0 else 2 * k)
    unit = [[F(i == j) for j in range(n)] for i in range(n)]; ys = unit; ks = unit
    for g in w: ys = [step(y, y, g)[0] for y in ys]; ks = [step(k, k, g)[1] for k in ks]
    fixed = kernel([[ys[j][i] - (i == j) for j in range(n)] for i in range(n)], n)
    forms = kernel([[ks[j][i] - (i == j) for j in range(n)] for i in range(n)], n)
    if len(fixed) < 2: continue
    mix = lambda B: [sum(z * v[i] for z, v in zip(co, B)) for co in [[random.randint(-3, 3) for _ in B]] for i in range(n)]
    y, z, k, l = mix(fixed), mix(fixed), mix(forms), mix(forms); f0 = [F(1)] * n; al = [F((-1) ** i) for i in range(n)]
    s1 = s2 = s3 = 0; start = (y, z, k, l)
    for g in w:
        i = abs(g) - 1; e = 1 if g > 0 else -1; det = lambda p, q: p[i] * q[i + 1] - p[i + 1] * q[i]
        t1, t2, t3 = e * det(k, l) * det(y, f0), e * det(al, k) * det(y, z), e * det(k, l) * det(y, z)
        (y2, k2), (z2, l2) = step(y, k, g), step(z, l, g)
        ok &= t1 == E1(k, l, y) - E1(k2, l2, y2) and t2 == E2(k, y, z) - E2(k2, y2, z2) and step(f0, al, g) == (f0, al)
        y, z, k, l = y2, z2, k2, l2; s1 += t1; s2 += t2; s3 += t3
    ok &= (y, z, k, l) == start and s1 == s2 == 0; controls += s3 != 0; count[n] = count.get(n, 0) + 1
print('(3) Lemma 2.2 on %d random closed braids (strands: number %s), Q itself not 0 for %d of them:' % (sum(count.values()), dict(sorted(count.items())), controls), 'ok' if ok and controls else 'FAIL')
