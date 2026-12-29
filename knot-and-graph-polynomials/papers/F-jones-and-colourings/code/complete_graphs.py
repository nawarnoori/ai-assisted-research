"""Complete graphs: the statement on the Jones polynomial has no analogue for all graphs (remark in Section 5).

For a graph G with positive edges the Kauffman bracket state sum gives, up to a unit,
  delta^(|V|+1) * "V_G" = Z_G(q, v) = sum over edge subsets S of q^(components of S) * v^|S|,
with q = delta^2 = x^2/t and v = -x, where x = t + 1. For a plane graph "V_G" is the Jones polynomial
of the alternating link of G. The statement tested is: "V_G" lies in J_d, where d + 1 is the nullity
modulo 3 of the Laplacian of G; equivalently Z_G lies in J_(|V| + 1 + d).
Here Z is computed from the colouring form of the Potts model, not from edge subsets:
  Z(q, v) = sum over partitions of the vertices into colour classes of q(q-1)...(q-b+1) * (1+v)^(edges inside classes).
"""
from fractions import Fraction
from math import comb
import itertools

def partitions(n):
    # all set partitions of range(n), as lists of block labels (restricted growth strings)
    def rec(prefix, mx):
        if len(prefix) == n:
            yield prefix; return
        for b in range(mx + 2):
            yield from rec(prefix + [b], max(mx, b))
    yield from rec([0], 0)

def pmul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c
def ppow(a, e):
    r = [1]
    for _ in range(e): r = pmul(r, a)
    return r
def v3(n):
    k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
def rank_mod3(M):
    M = [[a % 3 for a in r] for r in M]; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        inv = M[r][c]
        M[r] = [(a * inv) % 3 for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % 3 for a, b in zip(M[i], M[r])]
        r += 1
    return r

def test(n, edges):
    # Z as a polynomial in x after multiplying by t^n: q = x^2/t, so q^j * t^n = x^(2j) (x-1)^(n-j); 1 + v = 1 - x = -t
    # falling factorial q(q-1)...(q-b+1) times t^n = product over i<b of (x^2 - i t) times t^(n-b)
    tpoly = [-1, 1]              # t = x - 1
    total = [0]
    for part in partitions(n):
        b = max(part) + 1
        inside = sum(1 for (i, j) in edges if part[i] == part[j])
        term = ppow(tpoly, n - b)
        for i in range(b):
            term = pmul(term, [i, -i, 1])        # x^2 - i*(x - 1)
        term = pmul(term, ppow([1, -1], inside))  # (1 - x)^inside
        total = [a + c for a, c in itertools.zip_longest(total, term, fillvalue=0)]
    L = [[0] * n for _ in range(n)]
    for i, j in edges:
        L[i][i] += 1; L[j][j] += 1; L[i][j] -= 1; L[j][i] -= 1
    d = n - rank_mod3(L) - 1
    level = min(j + 2 * v3(c) for j, c in enumerate(total) if c != 0)
    return d, level - n - 1, total

for n in range(3, 8):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    d, lev, c = test(n, edges)
    print("K%d: d = %d, level of V_G = %d, %s; first coefficients of t^n Z in powers of x: %s" % (n, d, lev, "FAILS" if lev < d else "ok", c[:n + 7]))
