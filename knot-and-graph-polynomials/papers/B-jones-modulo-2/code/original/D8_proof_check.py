"""Finite checks behind the theorem: every allowed polynomial modulo 2 is the Jones polynomial
of a knot (report D8, section 2). All polynomial arithmetic is exact.

(V1) The 52-crossing braid u fixes the isotropic vector e, maps the module M3 into e-perp and
     maps e-perp into the line of e (so u lies in the group U_e of the report).
(V2) chi(u) = <cup1, (u - 1) cup2> and chi(s1^k u s1^-k) for k = -3..3.
(V3) Independent integer Jones polynomials (D8_check_bracket.py) of K(n, {}) and K(n, {0}):
     the difference is t^m * f modulo 2 for every n used, and the classes modulo f are listed.
(V4) Prediction V(n, S) = V(n, {}) + (sum over k in S of t^k) * Delta_n for random S,
     compared with the integer computation, including the power of t.
Usage: python3 -I D8_proof_check.py NUMBER_OF_RANDOM_KNOTS

Used in: Lemma 3.3 and Proposition 3.6 (first research version of the checks in ../../verify.py).
"""
import sys, random
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import D8_unipotents as M, D8_diagrams as Dg, D8_check_bracket as B
from D8_unipotents import ONE, ZERO, add, mul
def is_zero(x): return not x[1]
U = M.mat(Dg.U); E = M.E; C1, C2, C3 = [ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]
minus1 = lambda Mx: [[add(Mx[i][j], ONE if i == j else ZERO) for j in range(3)] for i in range(3)]
D = minus1(U)
print("V1: <e,e> = 0:", is_zero(M.form(E, E)), "; <e,cup1> = 0:", is_zero(M.form(E, C1)),
      "; Gram determinant d^3 is not zero, so e-perp = span(e, cup1)")
print("V1: (u-1)e = 0:", all(is_zero(x) for x in M.col(D, E)))
print("V1: (u-1)M3 in e-perp:", all(is_zero(M.form(E, M.col(D, x))) for x in (C1, C2, C3)))
c = M.col(D, C1)
print("V1: (u-1)cup1 in K e:", all(is_zero(add(mul(c[i], E[j]), mul(c[j], E[i]))) for i in range(3) for j in range(3)))
S1 = M.mat([1])
print("V1: s1 e = e:", M.col(S1, E) == E, "; s1 cup1 in e-perp:", is_zero(M.form(E, M.col(S1, C1))))
print("V1: u has exponent sum", sum(1 if g > 0 else -1 for g in Dg.U), "and length", len(Dg.U))
chi = lambda Mx: M.form(C1, M.col(minus1(Mx), C2))
cu = chi(U)
print("V2: chi(u) = s^%d * (%s in s) = t^%d * factors over F2 (in t):" % (cu[0], bin(cu[1]), cu[0] // 2), M.factor(M.int_t(cu[1])))
for k in range(-3, 4):
    ck = chi(M.mat(Dg.beta([k]) if k else Dg.U))
    print("V2: k = %d: chi(s1^k u s1^-k) = t^%d * chi(u):" % (k, (ck[0] - cu[0]) // 2), ck[1] == cu[1])
two = chi(M.mat(Dg.beta([0, 2]))); print("V2: chi for S = {0, 2} equals (1 + t^2) chi(u):", two == mul(cu, (0, 0b10001)))
# V3 and V4
def pd_of(n, ks): return Dg.pd(Dg.morse(ks, n))[0]
def vmod2(pd):
    v = B.jones(pd); assert sum(v.values()) == 1 and sum(k * x for k, x in v.items()) == 0
    return {k for k in v if v[k] % 2}
def mask(s, base): return sum(1 << (k - base) for k in s)
f = 1
for k in (3, 3, 3, 3, 7, 7): f = M.pm(f, k)
def residue(s):
    lo = min(s); return M.dm(mask(s, lo) << (lo % 12), f)[1]
classes = {}; delta = {}
for n in (0, 1, 2, 3, 4, 5):
    v0, v1 = vmod2(pd_of(n, [])), vmod2(pd_of(n, [0])); d = v0 ^ v1; lo = min(d)
    delta[n] = (v0, d)
    print("V3: n = %d: V(n,{}) mod 2 has exponents %s, class %s; Delta_n = t^%d * f: %s" % (n, sorted(v0), bin(residue(v0)), lo, mask(d, lo) == f))
    classes[n] = residue(v0)
mirror = lambda r: M.dm(sum(1 << (12 - i) for i in range(8) if r >> i & 1), f)[1]
allc = set(classes.values()) | {mirror(r) for r in classes.values()}
print("V3: classes reached by the knots and their mirror images:", len(allc), sorted(bin(r) for r in allc))
rnd = random.Random(7); ok = bad = 0
for _ in range(int(sys.argv[1])):
    n = rnd.choice([0, 1, 2, 3, 4, 5]); ks = sorted(rnd.sample(range(-4, 5), rnd.choice([1, 2, 3])))
    v0, d = delta[n]; want = set(v0)
    for k in ks: want ^= {e + k for e in d}
    got = vmod2(pd_of(n, ks)); ok += got == want; bad += got != want
    print("V4: n = %d S = %s crossings %d: %s" % (n, ks, len(pd_of(n, ks)), "agrees" if got == want else "DISAGREES"), flush=True)
print("V4: agree", ok, "disagree", bad)
