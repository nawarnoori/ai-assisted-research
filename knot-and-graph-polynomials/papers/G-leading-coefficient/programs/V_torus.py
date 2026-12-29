"""Torus links T(p, pm) from the closed formula of Rosso and Jones, compared with Proposition 7.2.
In terms of q = s = t^(1/2) up to sign and with [k] the quantum integers, the p-th tensor power of the two-dimensional
representation splits as the sum of mult(k) V_k (dimension k); the full twist acts on V_k by a scalar t^(+-(k^2-1)/4).
So V(T(p,pm)) = unit * sum_k mult(k) [k] t^(m (k^2-1)/4) / [2], with signs (-1)^(k-1) from [k] in the variable -s.
Here everything is evaluated as a power series in x = t+1 with rational arithmetic."""
from fractions import Fraction as F
from math import comb, factorial

def run(p, m, j):
    K = j + 2
    # u = -s, unknot value [2] = u + 1/u. Use t = u^2. sum over k = p+1-2r of mult * [k](u) * t^(-m(k^2-1)/4)
    # [k](u) = u^(k-1) + u^(k-3) + ... ; all exponents of u have the parity of p; factor u^p out, then integral powers of t.
    def tpow(a):                         # t^a = (-1)^a (1-x)^a
        c, r = F(1), []
        for i in range(K): r.append((-1) ** (a % 2) * c); c = c * F(-(a - i), i + 1)
        return r
    tot = [F(0)] * K
    for r in range(p // 2 + 1):
        k = p + 1 - 2 * r; mult = comb(p, r) - (comb(p, r - 1) if r else 0)
        base = m * (k * k - 1)
        # exponent of t: m(k^2-1)/4 ; relative to the smallest k this is an integer
        k0 = p + 1 - 2 * (p // 2); rel = (base - m * (k0 * k0 - 1)); assert rel % 4 == 0
        for i in range(k):
            num = (k - 1 - 2 * i) - p; assert num % 2 == 0
            v = tpow(rel // 4 + num // 2)
            tot = [a + mult * b for a, b in zip(tot, v)]
    # divide by [2] = u^{-1}(1+t) = u^{-1} x
    assert tot[0] == 0
    return tot[1:]
ok = True
for k in range(1, 9):
    for m in range(1, 7):
        c = run(2 * k, m, k); want = m ** k * factorial(2 * k) // factorial(k)
        good = all(z == 0 for z in c[:k - 1]) and abs(c[k - 1]) == want; ok &= good
        if not good: print('FAIL T(%d,%d)' % (2 * k, 2 * k * m), c, want)
print('T(2k,2km), k = 1..8, m = 1..6, |c_(k-1)| = m^k (2k)!/k!:', ok)
ok = True
for h in range(1, 9):
    for m in range(1, 7):
        c = run(2 * h + 1, 2 * m, h + 1); want = (4 * m) ** h
        for z in range(1, 2 * h + 2, 2): want *= z
        good = all(z == 0 for z in c[:h]) and abs(c[h]) == want; ok &= good
        if not good: print('FAIL T(%d,%d)' % (2 * h + 1, 2 * m * (2 * h + 1)), c, want)
print('T(2h+1,2m(2h+1)), h = 1..8, m = 1..6, |c_h| = (4m)^h (2h+1)!!:', ok)
print('T(4,4) check against |c_1| = 12:', run(4, 1, 2)[:2], ' T(3,6) against 12:', run(3, 2, 2)[:2])
