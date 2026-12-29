"""Independent checks for the referee report G2 (does not import or copy the G1 programs).

Laurent polynomials in t are dictionaries {exponent: coefficient}; p = 0 means integers.
Reduced Burau matrices in the basis c1, c2, c3 of Paper B, Proposition 5.1:
sigma_i c_i = -t c_i, sigma_i c_{i+1} = c_{i+1} + c_i, sigma_{i+1} c_i = c_i + t c_{i+1}.
"""
import random, sys
from itertools import product

def norm(f, p):
    return {e: (c % p if p else c) for e, c in f.items() if (c % p if p else c)}
def add(f, g, p, k=1):
    r = dict(f)
    for e, c in g.items(): r[e] = r.get(e, 0) + k * c
    return norm(r, p)
def mul(f, g, p):
    r = {}
    for e, c in f.items():
        for h, d in g.items(): r[e + h] = r.get(e + h, 0) + c * d
    return norm(r, p)
def bar(f): return {-e: c for e, c in f.items()}
def mm(A, B, p):
    out = []
    for row in A:
        r = []
        for j in range(len(B[0])):
            s = {}
            for k in range(len(B)): s = add(s, mul(row[k], B[k][j], p), p)
            r.append(s)
        out.append(r)
    return out
ONE = {0: 1}
ID = [[ONE if i == j else {} for j in range(3)] for i in range(3)]
def gen(i, p):
    """Matrix whose column j is sigma_i applied to c_j; the inverse is solved by hand."""
    M = [[dict(x) for x in r] for r in ID]; N = [[dict(x) for x in r] for r in ID]
    k = i - 1
    M[k][k] = {1: -1}; N[k][k] = {-1: -1}
    if k + 1 < 3: M[k][k+1] = {0: 1}; N[k][k+1] = {-1: 1}
    if k - 1 >= 0: M[k][k-1] = {1: 1}; N[k][k-1] = {0: 1}
    f = lambda X: [[norm(x, p) for x in r] for r in X]
    return f(M), f(N)
def rep(word, p):
    R = [r[:] for r in ID]
    for l in word: R = mm(R, GENS[p][l], p)
    return R
GENS = {}
for p in (0, 2, 3, 5, 7, 17):
    GENS[p] = {}
    for i in (1, 2, 3):
        GENS[p][i], GENS[p][-i] = gen(i, p)
def inv(w): return [-x for x in reversed(w)]
def red(w):
    o = []
    for x in w:
        if o and o[-1] == -x: o.pop()
        else: o.append(x)
    return o
def com(x, y): return red(x + y + inv(x) + inv(y))

ok = 0
def check(name, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + name)
    if not cond: sys.exit(1)
    ok += 1

# The form, up to a unit: c_i = s^(1-i) cup_i, G = delta on the diagonal, 1 beside it, delta = -(s+1/s).
# <c_i,c_j> = s^(i-1) s^(1-j) G_ij. Multiplying by s gives entries in t: diagonal -(t+1), <c_i,c_{i+1}> -> 1,
# <c_{i+1},c_i> -> t. The factor s is harmless for vanishing and for ratios.
def form(x, y, p):
    J = [[{1: -1, 0: -1}, {0: 1}, {}], [{1: 1}, {1: -1, 0: -1}, {0: 1}], [{}, {1: 1}, {1: -1, 0: -1}]]
    s = {}
    for i, j in product(range(3), repeat=2):
        s = add(s, mul(mul(bar(x[i]), J[i][j], p), y[j], p), p)
    return s
def app(M, x, p): return [r[0] for r in mm(M, [[c] for c in x], p)]
E1, E2 = [ONE, {}, {}], [{}, ONE, {}]

for p in GENS:
    g = GENS[p]
    check(f"p={p}: inverses", all(mm(g[i], g[-i], p) == ID for i in (1, 2, 3)))
    check(f"p={p}: braid relations", rep([1,2,1],p) == rep([2,1,2],p) and rep([2,3,2],p) == rep([3,2,3],p) and rep([1,3],p) == rep([3,1],p))
    B = [[ONE if i == j else {} for i in range(3)] for j in range(3)]
    check(f"p={p}: form preserved", all(form(app(g[i], x, p), app(g[i], y, p), p) == form(x, y, p) for i in (1,2,3) for x in B for y in B))
check("full twist is t^4 times the identity", rep([1,2,3]*4, 0) == [[{4: 1} if i == j else {} for j in range(3)] for i in range(3)])

def chi(M, p):
    """s * (1/s) * <cup1,(M-1)cup2> up to the common unit: cup1 = c1, cup2 = s c2, and form() carries one s."""
    y = app(M, E2, p)
    return form(E1, [add(y[i], E2[i], p, -1) for i in range(3)], p)

# Paper B's braid u, typed from equation (eq:u).
a, b = [1, -3], [2, 1, -3, -2]
def pw(w, k): return w * k if k > 0 else inv(w) * (-k)
u = []
for w, k in [(a,-1),(b,2),(a,1),(b,2),(a,1),(b,3),(a,1),(b,3),(a,1),(b,1),(a,-1),(b,1),(a,-2)]: u += pw(w, k)
u = red(u); print("letters of u:", len(u))
v2 = [ONE, {0: 1, 1: 1}, {2: 1}]
check("p=2: v isotropic, orthogonal to c1", form(v2, v2, 2) == {} and form(E1, v2, 2) == {})
U = rep(u, 2)
check("p=2: u fixes v", app(U, v2, 2) == v2)
want = {-4: 1}
for f in [{0:1,1:1}]*4 + [{0:1,1:1,2:1}]: want = mul(want, f, 2)
check("p=2: chi(u) = t^-4 (1+t)^4 (1+t+t^2)", chi(U, 2) == want)
u1 = red([1] + u + [-1]); U1 = rep(u1, 2)
check("p=2: chi(u') = t chi(u)", chi(U1, 2) == mul({1: 1}, chi(U, 2), 2))
check("p=2: matrices of u and u' do not commute", mm(U, U1, 2) != mm(U1, U, 2))
c = com(u, u1)
check("p=2: c is not the identity modulo 2", rep(c, 2) != ID)
for name, x in (("u", u), ("u'", u1)):
    d = com(c, x)
    check(f"[[u,u'],{name}] ({len(d)} letters): identity modulo 2", rep(d, 2) == ID)
    check(f"[[u,u'],{name}]: not the identity over Z", rep(d, 0) != ID)
    for q in (3, 5, 7, 17): check(f"[[u,u'],{name}]: not the identity modulo {q}", rep(d, q) != ID)

# Gibson-Williamson-Yacobi's word (their Section 5), multiplied by Delta^-27.
k = [int(x) for x in """1,3,1,3,1,3,2,2,1,3,3,2,2,1,3,3,2,2,2,1,3,1,3,2,1,2,1,3,1,3,2,1,2,1,3,1,3,2,2,2,1,3,3,
2,2,1,3,3,2,2,1,3,1,3,1,2,3,2,1,1,3,2,1,2,1,3,1,3,2,1,2,1,3,1,3,2,2,1,3,2,2,1,3,2,2,2,1,
3,3,2,2,1,3,3,2,2,1,3,1,2,3,2,1,1,3,2,1,2,1,3,1,3,2,1,2,1,3,1,2,3,2,1,1,3,2,2,1,3,3,2,
2,1,3,3,2,2,2,1,3,2,2,1,3,1,2,3,2,2,1,3,1,2,3,2,2,1,3,1,2,3,2,1""".replace("\n", "").split(",")]
D = [1,2,3,1,2,1]
kap = inv(D) * 27 + k
print("letters of the GWY word:", len(k), "after free reduction of Delta^-27 * word:", len(red(kap)))
def scalar(M): return all(M[i][j] == {} for i in range(3) for j in range(3) if i != j) and M[0][0] == M[1][1] == M[2][2]
check("GWY element is the identity modulo 5", rep(kap, 5) == ID)
check("GWY element is not the identity over Z", rep(kap, 0) != ID)

# Heisenberg algebra over F_17: unitary matrices fixing v = v(4,8,0). Build elements of U_v directly over the
# function field is awkward, so test the commuting criterion on the ratio identity used in step 3:
# conj(chi_g)*chi_h - conj(chi_h)*chi_g for chi_h = -t chi_g equals (t^-1 - t) chi_g conj(chi_g), never zero.
random.seed(1)
for p in (2, 3, 5, 7, 17):
    for _ in range(200):
        f = norm({random.randint(-6, 6): random.randrange(p) for _ in range(5)}, p)
        if not f: continue
        h = mul({1: -1}, f, p)
        lhs = add(mul(bar(f), h, p), mul(bar(h), f, p), p, -1)
        if lhs != mul({-1: 1, 1: -1}, mul(f, bar(f), p), p) or lhs == {}: check("criterion", False)
check("commutator scalar (1/t - t) chi conj(chi) is never zero in 5 characteristics", True)
v17 = [ONE, {0: 1, 1: 1}, mul({1: 1}, {0: 1 - 32, 1: 8}, 17)]
check("p=17: v(4,8,0) isotropic, orthogonal to c1, fixed by sigma_1",
      form(v17, v17, 17) == {} and form(E1, v17, 17) == {} and app(GENS[17][1], v17, 17) == v17)
print(ok, "checks passed")
