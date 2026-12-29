#!/usr/bin/env python3
"""Quick checks of the theorems of paper I. usage: python3 verify.py [seed]
Needs Python 3 only. If the Rust compiler rustc is installed, seven further programs are compiled and removed again.
The program prints PASS or FAIL for each check. The samples have fixed sizes, except in U9_check, which runs for a fixed time; so the same seed gives the same graphs.
It uses the programs U1_lib.py, U1_first.py, U1_planar.py, U1_jones.py, U1_shading.py, U2_section4.py, U2_matroid.py,
U5_small.py, U8_operators.py, U9_draw.py, U10_checks.py, U10_exchange.py, U2_check.rs, U5_check.rs, U6_tests.rs, U6_tests_b.rs, U9_check.rs and U10_rust in the folder programs; everything else is written here."""
import os, random, shutil, subprocess, sys, tempfile, time
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod
HERE = os.path.dirname(os.path.abspath(__file__)); PROG = os.path.join(HERE, 'programs')
sys.dont_write_bytecode = True
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261227
del sys.argv[1:]
sys.path.insert(0, PROG); os.chdir(PROG)
from U1_lib import graph_N, laplacian, snf, fitt, divides
from U1_first import check, K, KB, pet
from U1_planar import make, wheel
random.seed(seed); start = time.time(); failures = 0


def report(ok, text):
    global failures
    failures += not ok
    print(('PASS  ' if ok else 'FAIL  ') + text + '  [%.0f s]' % (time.time() - start), flush=True)


def run(*a): return subprocess.run([sys.executable, '-B'] + list(a), capture_output=True, text=True)
def ones(E): return [1] * len(E)
def data(n, E, w=None): w = w or ones(E); return graph_N(n, E, w), snf(laplacian(n, E, w))
def val(x, p):
    if x == 0: return 10 ** 6
    k = 0
    while x % p == 0: x //= p; k += 1
    return k
def dim(h, p): return sum(x % p == 0 for x in h)
def det(M):
    M = [r[:] for r in M]; n = len(M); s = 1; pv = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k]: M[k], M[i] = M[i], M[k]; s = -s; break
            else: return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n): M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // pv
        pv = M[k][k]
    return s * (M[-1][-1] if n else 1)
def connected(n, lo, hi, loops=True):
    E = [(random.randrange(i), i) for i in range(1, n)]
    for _ in range(random.randint(lo, hi)):
        a, b = random.randrange(n), random.randrange(n)
        if a != b or loops: E.append((a, b))
    return E
def glue(parts):
    n = 1; E = []
    for k, e in parts:
        f = lambda v: 0 if v == 0 else n + v - 1
        E += [(f(a), f(b)) for a, b in e]; n += k - 1
    return n, E


print('--- Table 1')
rows = [(K(4), [4, 4], 1, 15, 15, True), (glue([K(4)] * 2), [4] * 4, 16, 480, 480, True), (K(5), [5] * 3, 5, 110, 222, False),
        (KB(3, 3), [3, 3, 9], 3, 117, 78, True), (KB(4, 4), [4] * 4 + [16], 64, 5632, 8424, False), (pet, [2, 10, 10, 10], 20, 4680, 2172, False)]
ok = True
for g, h0, f0, a, b, good in rows:
    N, h = data(*g); ok &= [x for x in h if x != 1] == h0 and fitt(h, 2) == f0 and (N[1, 0], N[0, 1]) == (a, b) and divides(f0, b) == good
report(ok, 'Table 1: groups, Fitt_2, N[1,0], N[0,1] of the six graphs')
report(not check(*data(*KB(3, 3)))[0], 'K_{3,3} satisfies (D) for all (c,m)')

print('--- Section 3: Theorem 1 (forests)')
def forest(n, E, w, c, loops=False):
    L = laplacian(n, E, w); ed = [(a, b, x) for (a, b), x in zip(E, w) if a and b and (a != b or loops)]; tot = 0
    for e in range(c + 1):
        for J in combinations(ed, e):
            U = [z for a, b, _ in J for z in {a, b}]
            if len(set(U)) < len(U): continue
            f = prod(-x for _, _, x in J)
            for I in combinations([v for v in range(1, n) if v not in U], c - e):
                R = [v - 1 for v in range(1, n) if v not in U and v not in I]
                tot += f * det([[L[i][j] for j in R] for i in R])
    return tot
ok = True
for _ in range(300):
    n = random.randint(2, 6); E = connected(n, 0, 6); w = [random.randint(-4, 4) for _ in E]; N = graph_N(n, E, w)
    ok &= all(forest(n, E, w, c) == N.get((c, 0), 0) for c in range(n))
report(ok, 'Lemma 3.1: the formula for all c on 300 graphs with weights -4..4, loops included')
report(forest(2, [(0, 1), (1, 1)], [1, 1], 1) == 1 and forest(2, [(0, 1), (1, 1)], [1, 1], 1, True) == 0, 'the example with one loop after Lemma 3.1')
ok = True; t = f4 = 0
while t < 400:
    n, E = random.choice([K(5), K(6), KB(3, 3), KB(3, 4), pet]); w = [random.choice([1, 1, 2, 3, 5, -1, -2, 4, 6, 0]) for _ in E]
    h = snf(laplacian(n, E, w))
    if fitt(h, 2) == 1: continue
    t += 1; f4 += fitt(h, 4) != 1; N = graph_N(n, E, w); ok &= all(divides(fitt(h, 2 * c), v) for (c, m), v in N.items() if m == 0)
report(ok, 'Theorem 1 on 400 weighted graphs that are not planar, all with Fitt_2 != Z, %d with Fitt_4 != Z' % f4)
ok = True
for _ in range(100):
    n = random.randint(2, 6); E = connected(n, 0, 6); h = snf(laplacian(n, E, ones(E))); L = [[0] * n for _ in range(n)]
    for a, b in E:
        if a != b: L[a][a] += 1; L[b][b] += 1; L[a][b] -= 1; L[b][a] -= 1
    ok &= all(divides(fitt(h, c), sum(det([[L[i][j] for j in R] for i in R]) for R in combinations(range(n), n - 1 - c))) for c in range(n))
report(ok, 'remark on rooted forests, 100 graphs')

print('--- Section 4: duality')
def plane(steps):
    """a random connected plane multigraph as a rotation system; the half edges 2i and 2i+1 belong to the edge i"""
    E = []; rot = [[]]
    def succ(): return {q[k]: q[(k + 1) % len(q)] for q in rot for k in range(len(q))}
    for _ in range(steps):
        i = len(E)
        if i == 0 or random.random() < .45:
            v = random.randrange(len(rot)); E.append((v, len(rot))); rot[v].insert(random.randint(0, len(rot[v])), 2 * i); rot.append([2 * i + 1])
        else:
            own = {h: v for v, q in enumerate(rot) for h in q}; nx = succ(); h = random.randrange(2 * i); orb = [h]; z = nx[h ^ 1]
            while z != h: orb.append(z); z = nx[z ^ 1]
            g = random.choice(orb); a, b = own[h], own[g]; E.append((a, b))
            rot[a].insert(rot[a].index(h), 2 * i); rot[b].insert(rot[b].index(g), 2 * i + 1)
    nx = succ(); face = {}; f = 0
    for h in range(2 * len(E)):
        if h in face: continue
        while h not in face: face[h] = f; h = nx[h ^ 1]
        f += 1
    assert len(rot) + f == len(E) + 2
    return len(rot), E, f, [(face[2 * i], face[2 * i + 1]) for i in range(len(E))]
ok = True; nt = 0
for t in range(1500):
    n, E, f, D = plane(random.randint(4, 12)); w = [random.choice([1, -1]) if t % 2 else 1 for _ in E]
    N, h = data(n, E, w); M, hd = data(f, D, w); s = prod(w); nt += fitt(h, 2) != 1
    ok &= [x for x in h if x != 1] == [x for x in hd if x != 1] and all(v == s * M.get((m, c), 0) for (c, m), v in N.items())
    ok &= all(divides(fitt(h, 2 * (c + m)), v) for (c, m), v in N.items() if c == 0 or m == 0)
report(ok, 'Proposition 4.2, with formula (12) and K(G) = K(G*): 1500 plane graphs with their duals, half of them with signs, %d with Fitt_2 != Z' % nt)
ok = True; nt = 0
for _ in range(500):                                # Section 13.3: the incidence matrices of G and of its dual, each without one column, side by side
    n, E, f, D = plane(random.randint(4, 12)); r = n - 1; k = random.randrange(n); l = random.randrange(f)
    M = [[(v == b) - (v == a) for v in range(n) if v != k] for a, b in E]; Q = [[(v == b) - (v == a) for v in range(f) if v != l] for a, b in D]
    ok &= all(sum(x[i] * y[j] for x, y in zip(M, Q)) == 0 for i in range(r) for j in range(f - 1))
    P0 = [x + y for x, y in zip(M, Q)]; h = snf(laplacian(n, E, ones(E))); g = [x for x in h if x != 1]; nt += len(g) > 1
    ok &= all(len(x) == len(E) for x in P0) and abs(det(P0)) == prod(h) and [x for x in snf(P0) if x != 1] == g
report(ok, 'Section 13.3: the cokernel of [M | N] with the dual matrix as N is K(G), and |det| is the number of trees: 500 plane graphs, %d with K not cyclic' % nt)
a = snf(laplacian(3, [(0, 1), (1, 2), (0, 2)], [2, 1, 1])); b = snf(laplacian(2, [(0, 1)] * 3, [2, 1, 1]))
report(prod(a) == 5 and prod(b) == 4, 'the triangle with the weights 2, 1, 1 and its dual')
def levels(n, E):
    """levels of the recurrent configurations with the sink 0, by the burning test"""
    A = [[0] * n for _ in range(n)]
    for a, b in E: A[a][b] += 1; A[b][a] += 1
    deg = [sum(r) for r in A]; out = []; conf = [[]]
    for v in range(1, n): conf = [c + [z] for c in conf for z in range(deg[v])]
    for c in conf:
        burnt = {0}; more = True
        while more:
            more = [v for v in range(1, n) if v not in burnt and c[v - 1] >= deg[v] - sum(A[v][u] for u in burnt)]; burnt |= set(more)
        if len(burnt) == n: out.append(sum(c) - len(E) + deg[0])
    return out
ok = True
for g in (K(4), K(5), wheel(4), KB(3, 3)):
    l = levels(*g); N, h = data(*g); ok &= all(sum(comb(z, m) for z in l) == N.get((0, m), 0) for m in range(6))
report(ok, 'Remark 4.3: N[0,m] from the levels of the recurrent configurations for K_4, K_5, K_{3,3} and a wheel')

print('--- Section 5: Theorem 2 (failure)')
ok = True
def uni(p): return sum(Fraction(factorial(p), factorial(p - k)) * Fraction(p) ** (p - k - 1) / 2 for k in range(3, p + 1))
for p in (5, 7):
    N, h = data(*K(p)); ok &= h == [1] + [p] * (p - 2) and N[0, 1] == uni(p) and (N[0, 1] - N[1, 0]) % p == (p - 1) // 2
ok &= all(uni(p).denominator == 1 and uni(p) % p == (p - 1) // 2 for p in (5, 7, 11, 13, 17, 19, 23, 29, 31))
report(ok, 'Theorem 2, formula (13) and Remark 5.1: K_5 and K_7 completely, the residue for all primes from 5 to 31')
ok = True                                           # C[n]: connected graphs on n labelled vertices by the number of edges; F[n]: forests, in the same way
def pm(a, b): c = [0] * (len(a) + len(b) - 1); [c.__setitem__(i + j, c[i + j] + x * y) for i, x in enumerate(a) for j, y in enumerate(b)]; return c
C = {}; F = {0: [1]}
for n in range(1, 14):
    C[n] = [comb(n * (n - 1) // 2, i) for i in range(n * (n - 1) // 2 + 1)]
    for k in range(1, n):
        for i, x in enumerate(pm(C[k], [comb((n - k) * (n - k - 1) // 2, i) for i in range((n - k) * (n - k - 1) // 2 + 1)])): C[n][i] -= comb(n - 1, k - 1) * x
    F[n] = [0] * n
    for k in range(1, n + 1):                       # the tree that contains the first vertex has k vertices
        for i, x in enumerate(F[n - k]): F[n][i + k - 1] += comb(n - 1, k - 1) * (k ** (k - 2) if k > 1 else 1) * x
N, h = data(*K(5)); ok &= all(C[5][4 + m] == N.get((0, m), 0) for m in range(7)) and all(F[5][4 - c] == N[c, 0] for c in range(5))
for p in (3, 5, 7, 11, 13):
    q = (p - 1) // 2; R = [0] * (p * q + 1)
    for j in range(1, q + 1): R[p * j] = comb(q, j)
    ok &= len(C[p]) == len(R) and all((x - y) % p == 0 for x, y in zip(C[p], R)) and C[p][p] == uni(p)
    ok &= all((sum(x * (b - 1) ** (i - p + 1) for i, x in enumerate(C[p]) if i >= p - 1) - b ** q + 1) % p == 0 for b in range(2, p + 1))
report(ok, 'Section 5: the polynomial congruence for connected subgraphs of K_p and the values T(1,b), p = 3, 5, 7, 11, 13')
report(all(F[p][p - 1 - c] % p ** max(1, p - 2 - 2 * c) == 0 for p in (3, 5, 7, 11, 13) for c in range(p - 1)), 'Section 5: N[c,0] of K_p is divisible by p for c < p-1, and by p^(p-2-2c); p = 3, 5, 7, 11, 13')
N, h = data(*K(8))
report(h == [1] + [8] * 6 and fitt(h, 4) == 64 and N[1, 1] == 709936 and N[0, 2] == 4483360 and N[1, 1] % 64 and N[0, 2] % 64, 'Example 5.2: K_8 fails for (1,1) and (0,2)')
def spans(p, A):
    q = list(range(p))
    for a, b in A: a, b = q[a], q[b]; q = [a if z == b else z for z in q]
    return len(set(q)) == 1
X = {frozenset(map(frozenset, A)) for A in combinations(K(5)[1], 5) if spans(5, A)}
rot = lambda A, p: frozenset(frozenset((v + 1) % p for v in e) for e in A)
ok = len(X) == 222 and all(rot(A, 5) in X for A in X) and {A for A in X if rot(A, 5) == A} == {frozenset(frozenset((v, (v + d) % 5)) for v in range(5)) for d in (1, 2)}
for p in (5, 7, 11, 13):
    orb = {frozenset(frozenset((v, (v + d) % p)) for v in range(p)) for d in range(1, p)}
    ok &= len(orb) == (p - 1) // 2 and all(len(A) == p and rot(A, p) == A and spans(p, [tuple(e) for e in A]) for A in orb)
report(ok, 'the proof of Theorem 2 by rotation: the fixed sets for p = 5 among all 222 sets, and the sets E_d for p = 5, 7, 11, 13')
N5 = graph_N(*K(5), ones(K(5)[1])); a = sum(N5[0, i] * N5[0, 2 - i] for i in range(3)); h = snf(laplacian(*glue([K(5)] * 2), [1] * 20))
report(a % 5 == 4 and fitt(h, 4) == 25 and uni(7) % 7 == 3 and fitt([1] + [7] * 5, 4) == 7, 'Examples 5.2 and 5.3: two copies of K_5; K_7 on the torus')

print('--- Section 6: Theorem 3 (planarity)')
def subsets(n, E):
    N = defaultdict(int)
    def go(i, p, s):
        if i == len(E): c = len(set(p)) - 1; N[c, s - (n - 1 - c)] += 1; return
        go(i + 1, p, s); a, b = p[E[i][0]], p[E[i][1]]; go(i + 1, [a if z == b else z for z in p], s + 1)
    go(0, list(range(n)), 0); return N
def modify(n, E, k):                                # k > 0: k parallel edges, k < 0: a path of -k edges
    out = []
    for (a, b), z in zip(E, k):
        if z > 0: out += [(a, b)] * z
        else:
            for _ in range(-z - 1): out.append((a, n)); a = n; n += 1
            out.append((a, b))
    return n, out
mult = [1, 1, -2, 2, 2, 1, 2, 2, 1]
Y = modify(*KB(3, 3), mult); N, h = data(*Y); S = subsets(*Y)
report(Y[0] == 7 and len(Y[1]) == 14 and h == [1, 1, 1, 5, 5, 25] and N[0, 0] == S[0, 0] == 625 and N[0, 1] == S[0, 1] == 1576, 'the graph Y, by two methods')
def unicyclic(n, E, p):
    """N[0,1] modulo p for a graph with weights 1: transfer over the edges, only for nullity 0 and 1, components never lost"""
    last = {}
    for i, e in enumerate(E):
        for z in e: last[z] = i
    st = {(): (1, 0)}; seen = set()
    for i, (a, b) in enumerate(E):
        new = defaultdict(lambda: [0, 0]); fresh = {a, b} - seen; seen |= fresh
        for s, (u, v) in st.items():
            d = dict(s); d.update({z: -z - 1 for z in fresh})
            for use in (0, 1):
                e = dict(d); u1, v1 = u, v
                if use:
                    if e[a] == e[b]: u1, v1 = 0, u
                    else: x, y = e[a], e[b]; e = {z: x if l == y else l for z, l in e.items()}
                lost = False
                for z in {a, b}:
                    if last[z] == i:
                        l = e.pop(z)
                        if l not in e.values() and i < len(E) - 1: lost = True
                        if i == len(E) - 1 and e and l not in e.values(): lost = True
                if lost or not (u1 or v1): continue
                lab = {}; key = tuple((z, lab.setdefault(e[z], len(lab))) for z in sorted(e)); t = new[key]
                t[0] = (t[0] + u1) % p; t[1] = (t[1] + v1) % p
        st = {k: tuple(v) for k, v in new.items()}
    return sum(v for _, v in st.values()) % p
ok = all(unicyclic(n, E, 10 ** 9 + 7) == graph_N(n, E, ones(E))[0, 1] for n, E in [K(5), Y, KB(3, 3), pet, K(4)] + [(6, connected(6, 0, 6)) for _ in range(30)])
report(ok, 'self test of the count of connected subgraphs with one cycle')
def zero_sum(k, p):
    while True:
        a = [random.randrange(1, p) for _ in range(k - 1)]; x = -sum(a) % p
        if x: return a + [x]
def special_weights(five, p):                       # the weights of Section 6.2 as numbers 1, ..., p-1, and the number varrho
    if five: z = zero_sum(5, p); return [z[a] * z[b] % p for a, b in K(5)[1]], prod(z) % p
    y, z = zero_sum(3, p), zero_sum(3, p); return [y[a] * z[b - 3] % p for a, b in KB(3, 3)[1]], prod(y + z) % p
ok = True
for p in (2, 3, 5, 7, 11, 13) * 6:
    for five in (True, False):
        if p == 2: continue
        if p == 3 and five: z = [1, 1, 2, 1, 1]; w = [z[a] * z[b] % 3 for a, b in K(5)[1]]; q = prod(z) % 3
        else: w, q = special_weights(five, p)
        g = K(5) if five else KB(3, 3); N, h = data(*g, w); ok &= dim(h, p) == 3 and (N[0, 1] + 3 * q * q) % p == 0
        for e in range(len(w)): v = w[:]; v[e] = 0; ok &= (N[0, 0] - graph_N(*g, v)[0, 0]) % p == 0
report(ok, 'Lemma 6.1: rank, N[0,1] = -3 varrho^2 and the trees through an edge for p = 3, 5, 7, 11, 13')
ok = True; cnt = [0, 0]; size = 0
for z in range(60):                                 # G is made from G_0 by splitting vertices and adding edges, so E_1 and E_2 are known
    p = (5, 5, 7, 11)[z % 4]
    five = random.random() < .5; n0, H = K(5) if five else KB(3, 3); sizes = [random.choice([1, 1, 2, 3]) if i < 3 else 1 for i in range(n0)]
    vs = []; q = 0
    for z in sizes: vs.append(list(range(q, q + z))); q += z
    C = [(b[random.randrange(i)], b[i]) for b in vs for i in range(1, len(b))]; w, rho = special_weights(five, p)
    HE = [(random.choice(vs[a]), random.choice(vs[b])) for a, b in H]; D = [(random.randrange(q), random.randrange(q)) for _ in range(random.randint(0, 2))]
    n, E = modify(q, C + HE + D, [-p] * len(C) + w + [p] * len(D)); size = max(size, len(E))
    h = snf(laplacian(n, E, ones(E))); ok &= dim(h, p) == 3 and (unicyclic(n, E, p) + 3 * rho * rho) % p == 0; cnt[five] += 1
report(ok, 'proof of Theorem 3: G\' built for 60 random graphs that contain K_5 (%d) or K_{3,3} (%d) as a minor, p = 5, 7, 11, up to %d edges' % (cnt[1], cnt[0], size))
ok = True; cnt = [0, 0]
while min(cnt) < 60:
    n, E = random.choice([K(5), K(6), KB(3, 3), KB(3, 4), pet, KB(4, 4), K(4), wheel(4), wheel(6)]); w = [random.choice([1, 1, 1, 2, 2, 3]) for _ in E]; N, h = data(n, E, w)
    for i, p in enumerate((2, 3)):
        if dim(h, p) >= 3: cnt[i] += 1; ok &= N[0, 1] % p == 0
report(ok, 'Remark 6.3: p divides N[0,1] if three invariant factors are divisible by p = 2 (%d graphs) or p = 3 (%d graphs)' % tuple(cnt))
a = 0
for _ in range(300):
    n, E = make(); h = snf(laplacian(n, E, ones(E)))
    if fitt(h, 2) != 1: a += 1; ok &= divides(fitt(h, 2), graph_N(n, E, ones(E))[0, 1])
report(ok, 'Theorem 3, planar direction: 300 planar graphs with parallel edges and paths, %d with Fitt_2 != Z' % a)

print('--- Section 7: Theorem 4 and Corollary 5 (planar graphs)')
ok = True; t = f4 = zero = mixed = 0
while t < 1200:
    n, E = make()
    if len(E) > 24: continue
    M = random.choice([1, 2, 3, 5]); w = [random.choice([0, M, -M, 2 * M, -2 * M, 3 * M]) if random.random() < .5 else random.randint(-6, 6) for _ in E]
    h = snf(laplacian(n, E, w))
    if fitt(h, 2) == 1: continue
    t += 1; f4 += fitt(h, 4) != 1; zero += 0 in w; N = graph_N(n, E, w); ok &= not check(N, h)[0]
report(ok, 'Theorem 4: 1200 planar graphs with weights, all with Fitt_2 != Z, %d with Fitt_4 != Z, %d with a weight 0' % (f4, zero))
class Ring:
    """Z/N[y]/(y^e); elements are numbered tuples; ideals are computed as sets"""
    def __init__(s, N, e):
        s.el = [()]
        for _ in range(e): s.el = [a + (z,) for a in s.el for z in range(N)]
        s.N, s.e, s.zero, s.one = N, e, (0,) * e, (1,) + (0,) * (e - 1)
    def add(s, a, b): return tuple((x + y) % s.N for x, y in zip(a, b))
    def neg(s, a): return tuple(-x % s.N for x in a)
    def mul(s, a, b): return tuple(sum(a[i] * b[k - i] for i in range(k + 1)) % s.N for k in range(s.e))
    def det(s, M):
        if not M: return s.one
        t = s.zero
        for j, x in enumerate(M[0]):
            if any(x): d = s.mul(x, s.det([r[:j] + r[j + 1:] for r in M[1:]])); t = s.add(t, s.neg(d) if j % 2 else d)
        return t
    def ideal(s, gens):
        I = {s.zero}
        for g in set(gens):
            if g not in I: G = {s.mul(g, a) for a in s.el}; I = {s.add(a, b) for a in I for b in G}
        return I
    def fail(s, n, E, w):
        """pairs (c,m) that violate (D), and the number of pairs with a proper ideal and N[c,m] != 0"""
        L = [[s.zero] * n for _ in range(n)]; N = {}
        for (a, b), x in zip(E, w):
            if a != b:
                for i, j, z in ((a, a, x), (b, b, x), (a, b, s.neg(x)), (b, a, s.neg(x))): L[i][j] = s.add(L[i][j], z)
        def go(i, p, x, k):
            if i == len(E): c = len(set(p)) - 1; q = (c, k - (n - 1 - c)); N[q] = s.add(N.get(q, s.zero), x); return
            go(i + 1, p, x, k); a, b = p[E[i][0]], p[E[i][1]]; go(i + 1, [a if z == b else z for z in p], s.mul(x, w[i]), k + 1)
        go(0, list(range(n)), s.one, 0); F = {}; bad = []; real = 0
        for (c, m), v in N.items():
            q = n - 1 - 2 * (c + m)
            if q <= 0: continue
            if q not in F: F[q] = s.ideal([s.det([[L[i][j] for j in J] for i in I]) for I in combinations(range(1, n), q) for J in combinations(range(1, n), q)])
            real += c + m > 0 and len(F[q]) < len(s.el) and any(v)
            if v not in F[q]: bad.append((c, m))
        return bad, real
ok = True; real = tot = 0
for N, e in ((4, 1), (8, 1), (9, 1), (12, 1), (2, 3), (4, 2)):
    A = Ring(N, e); t = 0
    while t < 60:
        n, E = make()
        if not 4 <= n <= 6 or len(E) > 10: continue
        q = [a for a in A.el if a[0] % 2 == 0] if N % 2 == 0 else [a for a in A.el if a[0] % 3 == 0]
        w = [random.choice(A.el if random.random() < .6 else q) for _ in E]; b, r = A.fail(n, E, w); ok &= not b; real += r; tot += 1; t += 1
report(ok and real > 0, 'Theorem 4 over Z/4, Z/8, Z/9, Z/12, F_2[y]/(y^3), Z/4[y]/(y^2): %d weighted planar graphs, %d pairs (c,m) with a proper ideal and N[c,m] != 0' % (tot, real))
A = Ring(25, 1); report((0, 1) in A.fail(*K(5), [A.one] * 10)[0], 'control: K_5 over Z/25 violates (D) for (0,1)')
ok = ok3 = okNR = okTwo = okCon = True; nCon = 0; t = f4 = d3 = b2 = 0
while t < 700:
    n, E = make(); h = snf(laplacian(n, E, ones(E)))
    if fitt(h, 2) == 1: continue
    t += 1; f4 += fitt(h, 4) != 1; N = graph_N(n, E, ones(E)); two, hyp, C = check(N, h); ok &= not two and not hyp
    d = dim(h, 3); f = min(d, (d + 1) // 2 + 2); d3 += d >= 2
    ok3 &= all(2 * val(c, 3) + j >= f for j, c in enumerate(C)) and val(C[0], 3) >= d and all(val(C[j], 3) >= d - 2 * j + 1 for j in range(1, d // 2 + 1))
    b = dim(h, 2); b2 += b >= 2; F = defaultdict(int)
    for (c, m), v in N.items(): F[c + m] += v
    G2 = lambda k, i: sum(comb(m, i) * N.get((k - m, m), 0) for m in range(i, k + 1))
    okTwo &= all(val(G2(k, i), 2) >= b - k - i for k in range(b + 1) for i in range(k + 1))
    okTwo &= all(val(sum(v for (c, m), v in N.items() if c + m == k and c % 2 == z), 2) >= b - k - 1 for k in range(b) for z in (0, 1))
    okCon &= all(divides(2 ** (k - i) * fitt(h, 2 * k), G2(k, i)) for k in range(b // 2 + 1) for i in range(k + 1)); nCon += b >= 3 and h[-3] % 4 == 0
    okNR &= all(val(F[k], 2) >= b - k and (k >= len(C) or val(C[k], 2) >= b - k) for k in range(b + 1))
report(ok, 'Theorem 4 and Corollary 5 with weights 1: 700 planar graphs with Fitt_2 != Z, %d with Fitt_4 != Z' % f4)
def activities(n, E):
    out = []
    for S in combinations(range(len(E)), n - 1):
        def comp(T):
            p = list(range(n))
            for i in T: a, b = p[E[i][0]], p[E[i][1]]; p = [a if z == b else z for z in p]
            return p
        if len(set(comp(S))) > 1: continue
        ia = ea = 0
        for e in range(len(E)):
            if e in S:
                p = comp([i for i in S if i != e]); ia += all(i >= e for i in range(len(E)) if p[E[i][0]] != p[E[i][1]])
            else:
                a, b = E[e]; ea += a == b or all(i > e for i in S if (lambda p: p[a] != p[b])(comp([j for j in S if j != i])))
        out.append((ia, ea))
    return out
def binom(a, j): return prod(a - i for i in range(j)) // factorial(j)
ok = True
for _ in range(60):
    n = random.randint(2, 5); E = connected(n, 0, 5); N, h = data(n, E); C = check(N, h)[2]; A = activities(n, E)
    ok &= all(C[j] == (-1) ** j * sum(binom(a - b, j) for a, b in A) for j in range(len(C)))
    ok &= all(N.get((c, m), 0) == sum(comb(a, c) * comb(b, m) for a, b in A) for c in range(n) for m in range(len(E)))
report(ok, 'formula (6) for gamma_j and the formula for N[c,m] by activities, 60 graphs')
P = (1 << 61) - 1; J = 6
def mul(a, b, p=P):
    r = [0] * (J + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(J + 1 - i): r[i + j] += x * b[j]
    return [x % p for x in r] if p else r
def series(n, E, W):                                # F(G,w) up to x^J with coefficients modulo P, by all subsets
    r = n - 1; tot = [0] * (J + 1); tp = [[1] + [0] * J]
    for _ in range(n): tp.append(mul(tp[-1], [P - 1] * (J + 1)))
    def go(i, p, s, k):
        if i == len(E):
            c = len(set(p)) - 1; e = c + k - (r - c); q = mul(s, tp[c])
            for j in range(J + 1 - e): tot[j + e] = (tot[j + e] + q[j]) % P
            return
        go(i + 1, p, s, k); a, b = p[E[i][0]], p[E[i][1]]; go(i + 1, [a if z == b else z for z in p], mul(s, W[i]), k + 1)
    go(0, list(range(n)), [1] + [0] * J, 0); return tot
ok = True; con = lambda z: [z % P] + [0] * J
for _ in range(60):
    n = random.randint(1, 4); E = connected(n, 1, 3); W = [[random.randrange(P) for _ in range(J + 1)] for _ in E]; lam = random.randrange(1, P); w = random.randint(-6, 6)
    A = series(n, E, [con(lam * w)] + W[1:]); B = series(n, [E[0]] + E, [con(lam), [lam * (w - 1) * pow(-lam, j, P) % P for j in range(J + 1)]] + W[1:])
    F0 = series(n, E, W); new = [[1] * (J + 1), con(-1)]; a, b = random.randrange(n), random.randrange(n)
    z = random.randrange(n); E2 = [tuple(n if v == z and random.random() < .5 else v for v in e) for e in E] + [(n + 1, z), (n + 1, n)]
    ok &= A == B and series(n, E + [(a, b)] * 2, W + new) == F0 and series(n + 2, E2, W + new) == mul(F0, [P - 1] * (J + 1))
report(ok, 'Section 10.3: the replacement of an edge by two units, and Lemma 10.4 for the series: 60 graphs with random power series as weights')

ok = True
for _ in range(60):
    n = random.randint(1, 4); E = connected(n, 0, 4); g = [1] + [0] * J
    if n == 1 and not E: continue
    for _ in range(n - 1): g = mul(g, [1] * (J + 1))
    full = [sum(v * (-1) ** c * comb(j - c - 1, m1 - 1) if m1 else v * (-1) ** c * (j == c) for (c, m1), v in graph_N(n, E, ones(E)).items() if j >= c + m1) for j in range(J + 1)]
    ok &= series(n, E, [[1] * (J + 1)] * len(E)) == mul(g, full)
report(ok, 'Section 10.1: F for the weights 1/(1-x) is (1-x)^(-r) T(1-x, 1/(1-x)), 60 graphs')

print('--- Sections 8 and 9: the drawing, the operators and the determinants')
a = run('U8_operators.py'); report(a.returncode == 0 and '(1) relations checked: 1724' in a.stdout and '(2) random sweeps checked: 1500' in a.stdout and "'determinant formula': 381, 'sign as predicted': 381" in a.stdout,
    'Lemma 8.2 on all basis vectors for n = 1, ..., 5; Proposition 8.4 and the group of M_0 on 1500 random drawings; Lemmas 9.1 and 9.2 with the sign on 381')
print('--- Section 10.3: closed braids')
def h_op(i, v, t):                                  # h_i on {bit mask: number modulo P}; i = 1, ..., n-1
    o = {}; a, b = 1 << (i - 1), 1 << i
    for S, c in v.items():
        if bool(S & a) == bool(S & b): continue
        c = c * (t if S & a else 1) % P; S &= ~(a | b)
        for T in (S | a, S | b): o[T] = (o.get(T, 0) + c) % P
    return {S: c for S, c in o.items() if c}
ok = True
for n in range(2, 7):
    t = random.randrange(2, P)
    for S in range(1 << n):
        v = {S: 1}
        for i in range(1, n):
            u = h_op(i, v, t); ok &= h_op(i, u, t) == {k: c * (t + 1) % P for k, c in u.items()}
            for j in range(1, n):
                if abs(i - j) == 1: ok &= h_op(i, h_op(j, u, t), t) == {k: c * t % P for k, c in u.items()}
                elif i != j: ok &= h_op(j, u, t) == h_op(i, h_op(j, v, t), t)
report(ok, 'formula (24): the relations for n = 2, ..., 6, at random values of t')
def loops(n, word):                                 # closed curves of the picture of a product of turn-backs
    p = {}
    def join(a, b): p.setdefault(a, []).append(b); p.setdefault(b, []).append(a)
    k = len(word)
    for l, i in enumerate(word):
        for s in range(1, n + 1):
            if s not in (i, i + 1): join((l, s, 'u'), (l, s, 'd'))
        join((l, i, 'd'), (l, i + 1, 'd')); join((l, i, 'u'), (l, i + 1, 'u'))
    for l in range(k):
        for s in range(1, n + 1): join((l, s, 'u'), ((l + 1) % k, s, 'd'))
    seen = set(); c = 0
    for z in p:
        if z in seen: continue
        c += 1; st = [z]
        while st:
            y = st.pop()
            if y not in seen: seen.add(y); st += p[y]
    return c if k else n
ok = True
for _ in range(400):
    n = random.randint(1, 6); word = [random.randint(1, n - 1) for _ in range(random.randint(0, 9))] if n > 1 else []; t = random.randrange(2, P); tr = 0
    for S in range(0, 1 << n, 2):
        v = {S: 1}
        for i in word: v = h_op(i, v, t)
        tr += pow(t, bin(S).count('1'), P) * v.get(S, 0)
    l = loops(n, word); e = n + len(word) - l; ok &= e % 2 == 0 and (tr - pow(t, e // 2, P) * pow(t + 1, l - 1, P)) % P == 0
report(ok, 'the trace of 400 random products against the number of closed curves')
def minors(M, q): h = snf(M) if M else []; return prod(h[:q]) if q > 0 else 1
ok = True; nt = t = 0
while nt < 250:                                     # the coefficients of the trace over R = Z with arbitrary g = g0 + g1 x
    n = random.randint(3, 6); word = [random.randint(1, n - 1) for _ in range(random.randint(n - 1, 9))]; t += 1
    g = [(random.choice([1, -1, 1, -1, 2, -2, 3, 0]), random.randint(-2, 2)) for _ in word]; B = [[int(i == j) for j in range(n)] for i in range(n)]
    for i, (a, _) in zip(word, g):
        d = [a * (u - v) for u, v in zip(B[i], B[i - 1])]; B[i - 1] = [u + v for u, v in zip(B[i - 1], d)]; B[i] = [u + v for u, v in zip(B[i], d)]
    M = [[int(i == j) - B[i][j] for j in range(1, n)] for i in range(1, n)]
    if minors(M, n - 3) == 1: continue
    nt += 1; tot = [0] * (J + 1); T = [-1, 1] + [0] * (J - 1)
    for S in range(0, 1 << n, 2):
        v = {S: [1] + [0] * J}
        for i, (a, b) in zip(word, g):
            o = {k: c[:] for k, c in v.items()}; G = [a, b] + [0] * (J - 1); x, y = 1 << (i - 1), 1 << i
            for k, c in v.items():
                if bool(k & x) == bool(k & y): continue
                c = mul(c, G, 0); c = mul(c, T, 0) if k & x else c
                for z in ((k & ~(x | y)) | x, (k & ~(x | y)) | y): o[z] = [p + q for p, q in zip(o.get(z, [0] * (J + 1)), c)]
            v = o
        c = v.get(S, [0] * (J + 1))
        for _ in range(bin(S).count('1')): c = mul(c, T, 0)
        tot = [p + q for p, q in zip(tot, c)]
    ok &= all(divides(minors(M, n - 1 - 2 * j), tot[j]) for j in range(J + 1))
report(ok, 'the coefficients of the trace, over the integers with parameters g_0 + g_1 x: 250 products for which the condition on the coefficient of x is not empty')
a = run('U2_section4.py'); report(a.returncode == 0 and 'moves checked on 200' in a.stdout and 'operator identity ok' in a.stdout and 'on 300 closed braids' in a.stdout,
    'Lemma 10.4 on 200 weighted graphs; the factorisation, the trace and the group on 300 closed braids, both colourings')
a = run('U1_shading.py'); report(a.returncode == 0 and 'checked: 200' in a.stdout, 'the trace and the group with other programs, 200 closed braids')

print('--- Sections 10.1 and 10.2: links and the prime 3')
ok = True; nm = 0
for _ in range(300):                                # closed braids with random signs, the bracket as a sum over states at a random value A modulo P
    n = random.randint(2, 5); word = list(range(1, n)) + [random.randint(1, n - 1) for _ in range(random.randint(0, 8 - n))]; random.shuffle(word); sg = [random.choice([1, -1]) for _ in word]
    A = random.randrange(2, P); Ai = pow(A, -1, P); d = (-A * A - Ai * Ai) % P; pw = lambda k: pow(A, k, P) if k >= 0 else pow(Ai, -k, P); k = len(word); br = 0
    for S in range(1 << k):                         # bit 1: turn-back, bit 0: identity; a positive crossing has the coefficient A for the identity
        br += pw(sum(s if not S >> l & 1 else -s for l, s in enumerate(sg))) * pow(d, loops(n, [i for l, i in enumerate(word) if S >> l & 1]) - 1, P)
    wr = sum(sg); V = br * pw(-3 * wr) * (-1) ** abs(wr) % P; t = pw(-4); x = (1 + t) % P
    for col in (0, 1):                              # faces: (gap, number of the crossings in this gap below, cyclic)
        per = {j: [l for l, i in enumerate(word) if i == j] for j in range(n + 1)}; idx = {}
        def face(j, l): c = per[j]; z = sum(q < l for q in c); return idx.setdefault((j, z % len(c) if c else 0), len(idx))
        E = []; w = []
        for l, (i, s) in enumerate(zip(word, sg)):
            if i % 2 == col: E.append((face(i, l), face(i, l + 1))); joins = s == 1
            else: E.append((face(i - 1, l), face(i + 1, l))); joins = s == -1
            w.append(-pow(t, -1, P) % P if joins else P - 1)
        nv = len(idx); r = nv - 1; F = 0; ti = pow(t, -1, P)
        def go(l, p, y, c):
            global F
            if l == k: q = len(set(p)) - 1; F += y * pow(ti, q, P) * pow(x, 2 * q + c - r, P); return
            go(l + 1, p, y, c); a, b = p[E[l][0]], p[E[l][1]]; go(l + 1, [a if z == b else z for z in p], y * w[l] % P, c + 1)
        F = 0; go(0, list(range(nv)), 1, 0); np = sum(z != P - 1 for z in w); nm += 1
        ok &= V == (-1) ** abs(wr + r) * pw(-(2 * r + np - (k - np) + 3 * wr)) * F % P
report(ok, 'Proposition 10.1 on 300 closed braids with random crossings, both colourings')
ok = True                                           # the bracket of a signed graph as printed by Noble and Welsh, p. 107, and F(G,w) with the weights (22)
for _ in range(200):
    n = random.randint(1, 5); E = connected(n, 1, 4); r = n - 1; sg = [random.choice([1, -1]) for _ in E]
    A = Fraction(random.choice([2, 3, 5, -2]), random.choice([1, 7])); t0 = A ** -4; x0 = 1 + t0; br = F0 = Fraction(0)
    for B in range(1 << len(E)):
        X = [i for i in range(len(E)) if B >> i & 1]; comp = list(range(n))
        for i in X: a, b = comp[E[i][0]], comp[E[i][1]]; comp = [a if z == b else z for z in comp]
        rk = n - len(set(comp)); c = r - rk; m = len(X) - rk; neg = sum(sg[i] < 0 for i in X)
        br += A ** (4 * (rk - neg)) * (-A ** 4 - 1) ** (r + len(X) - 2 * rk)
        F0 += prod((1 / (1 - x0) if sg[i] > 0 else Fraction(-1) for i in X), start=Fraction(1)) * t0 ** -c * x0 ** (c + m)
    pre = A ** (sg.count(-1) - sg.count(1) - 2 * r); ok &= pre * br == (-1) ** r * pre * F0 and br != 0 or br == F0 == 0
report(ok, 'Section 10.1: the bracket of Schwaerzler and Welsh, as printed by Noble and Welsh, is (-1)^r A^(n_- - n_+ - 2r) F(G,w): 200 signed graphs')
a = run('U1_jones.py'); report(a.returncode == 0 and 'alternating diagrams checked: 600' in a.stdout, 'formula (23) and the homology group on 600 alternating diagrams')
report(ok3, 'Proposition 10.2 on the 700 planar graphs above, %d with d >= 2' % d3)
a = check(*data(*wheel(4)))[2]; b = check(*data(*KB(3, 3)))[2]; c = check(*data(*K(6)))[2]
report(a[1] == 0 and b[1] == -39 and c[1] == 2580 and dim(snf(laplacian(*K(6), [1] * 15)), 3) == 4, 'the examples: a wheel, K_{3,3}, K_6')
def mz(p, q): s = p[1] * q[1]; return (p[0] * q[0] - 3 * s, p[0] * q[1] + p[1] * q[0] + 3 * s)      # Z[x]/(x^2-3x+3)
ok = True
for g in [K(5), K(6), KB(3, 3), KB(3, 4), pet] + [(6, connected(6, 0, 8)) for _ in range(40)]:
    N, h = data(*g); pu = [(1, 0)]; pv = [(1, 0)]; a = b = 0; V = mz((0, -1), (2, -1))
    for _ in range(len(g[1]) + 1): pu.append(mz(pu[-1], (0, -1))); pv.append(mz(pv[-1], V))
    for (c, m), x in N.items(): q = mz(pu[c], pv[m]); a += x * q[0]; b += x * q[1]
    ok &= a * a + 3 * a * b + 3 * b * b == 3 ** dim(h, 3)
report(ok, "Jaeger's value |T(-t,-1/t)|^2 = 3^d at t = exp(i pi/3) on 45 graphs")

print('--- Section 11: the prime 2')
report(okTwo, 'Theorem 6 and Corollary 11.3(4) on the 700 planar graphs above')
report(okCon, 'Conjecture 11.5 on the 700 planar graphs above, %d of them with 4 | the third largest invariant factor' % nCon)
N, h = data(*glue([K(5), K(4)])); report([x for x in h if x != 1] == [5, 20, 20] and dim(h, 2) == 2 and fitt(h, 2) == 5 and N[0, 1] == 5427, 'Section 11.8: K_5 and K_4 glued at a vertex violate the statement of Conjecture 11.5')
a = run('U10_checks.py').stdout
report('all identities hold on 150 random graphs' in a, 'formulas (29) to (33), the formula for the difference, and the formulas of Lemma 11.2 on 150 random graphs')
report("special K [2, 2, 2, 6, 62280] b 5 N10,N01 4260568 13807144 LV fails at [] Theorem B fails at [(2, 1)]" in a and 'S_{2,1}= 85637042' in a, 'the graph with 30 edges in Section 11.7')
src = open('U10_checks.py').read(); i = src.index('special=(11,['); j = src.index('])', i); sp = eval(src[i + 8:j + 2]); tx = open(os.path.join(HERE, 'sections', '11-prime-two.tex')).read()
i = tx.index('$01$, $04$'); tx = tx[i:tx.index('\\end{center}', i)].replace('\\mathrm a', 'a').replace('$', '').replace('\n', ' ').split(','); tx = [z.strip().replace(' ', '') for z in tx]
report(len(tx) == 30 and sorted(tuple(sorted(int(c, 11) for c in z)) for z in tx) == sorted(tuple(sorted(e)) for e in sp[1]), 'its list of edges in the paper is the list in the program')
b = [l for l in a.splitlines() if l.startswith('   with N[')]
report(len(b) == 2 and 'Theorem 4 [], remark c_j at j=[], Noble-Royle at k=[2, 3]' in b[0] and 'Theorem 4 [], remark c_j at j=[], Noble-Royle at k=[], signed sums at k=[4], Theorem B [(3, 1)' in b[1], 'Example 11.4: the two lists of numbers')
report('[1, 5, 5, 5] after one unweighted exchange of a triangle for a star [1, 1, 1, 3, 45]' in run('U10_exchange.py').stdout, 'Section 13.1: one exchange in K_5 changes the invariant factors 5, 5, 5 to 3, 45')

print('--- Section 12: wheels, sharpness and matroids')
Fib = [0, 1]
while len(Fib) < 900: Fib.append(Fib[-1] + Fib[-2])
ok = all((lambda N: N[1, 0] == N[0, 1] == n * Fib[2 * n - 1])(data(*wheel(n))[0]) for n in range(3, 11))
primes = [p for p in range(3, 400) if p != 5 and all(p % q for q in range(2, p))]
for p in primes:
    n = p - 1 if Fib[p - 1] % p == 0 else p + 1; ok &= Fib[n] % p == 0 and Fib[2 * n - 1] % p == 1 and n >= 4 and n % 2 == 0
    if p < 30: ok &= dim(snf(laplacian(n + 1, [(0, i) for i in range(1, n + 1)] + [(i, i % n + 1) for i in range(1, n + 1)], [1] * (2 * n))), p) == 2
report(ok, 'Lemma 12.1 for the wheels with 3 to 10 spokes, and the choice of n in Proposition 12.2 for the odd primes below 400')
def times(A, B, k):
    R = defaultdict(int)
    for (a, b), x in A.items():
        for (c, m), y in B.items():
            if a + c + b + m <= k: R[a + c, b + m] += x * y
    return R
Q7 = (4, [tuple(map(int, z)) for z in '01 01 02 02 03 03 12 13 23'.split()]); ok = True; cnt = 0
ok &= [data(*Q7)[0][z] for z in ((1, 0), (0, 1))] == [33, 111] and [data(*K(4))[0][z] for z in ((1, 0), (0, 1))] == [15, 15]
for p, g in ((2, K(4)), (3, wheel(4)), (5, Q7), (7, wheel(8))):
    A = data(*g)[0]; C = graph_N(p, [(i, (i + 1) % p) for i in range(p)], [1] * p); ok &= dim(data(*g)[1], p) == 2 and A[1, 0] % p != 0 and A[0, 1] % p != 0
    for k in range(4):
        for l in range(4):
            N = {(0, 0): 1}
            for _ in range(k): N = times(N, A, k)
            for _ in range(l): N = times(N, C, k)
            for c in range(k + 1):
                z = comb(k, c) * A[1, 0] ** c * A[0, 1] ** (k - c) * p ** l; ok &= (N[c, k - c] - z) % p ** (l + 1) == 0; cnt += comb(k, c) % p != 0
report(ok, 'Proposition 12.3: the congruence for p = 2, 3, 5, 7, all c + m <= 3 and up to 3 cycles; the exponent is attained in %d cases' % cnt)
a = run('U2_matroid.py').stdout
report('R_10 unimodular True factors [1, 3, 3, 3, 6] Fitt_2 9 N00,N10,N01 162 195 195 in Fitt_2: False False' in a and 'M*(K_5) unimodular True factors [1, 1, 1, 5, 5, 5] Fitt_2 5 N00,N10,N01 125 222 110 in Fitt_2: False True' in a,
    'the matroids R_10 and the dual of K_5')

print('--- Section 13: comparison with Noble and Royle')
report(okNR, 'statement (4) and its analogue for gamma_j on the 700 planar graphs above, %d with b >= 2' % b2)
five = Q7; ok = True
for g, p, f in ((wheel(4), 3, 104), (five, 5, 144), (wheel(8), 7, 9760), (wheel(5), 11, 340)):
    N, h = data(*g); ok &= dim(h, p) == 2 and N[1, 0] + N[0, 1] == f and f % p != 0
report(ok, 'the four planar graphs for p = 3, 5, 7, 11')
N, h = data(*five)
report(len(five[1]) == 9 and laplacian(*five, ones(five[1])) == [[4, -1, -1], [-1, 4, -1], [-1, -1, 4]] and h == [1, 5, 10] and (N[1, 0], N[0, 1]) == (33, 111), 'the graph Q for p = 5: Laplacian 5I - J, K = Z/5 + Z/10, N[1,0] = 33, N[0,1] = 111')
a = run('U5_small.py').stdout; report("distinct 9" in a, 'K_5 becomes K_5 without an edge by two exchanges and one parallel reduction')

print('--- Larger tests with the second and third sets of programs (Rust)')
if shutil.which('rustc'):
    with tempfile.TemporaryDirectory() as tmp:
        for z in ('U2_check', 'U5_check', 'U6_tests', 'U6_tests_b', 'U9_check'): subprocess.run(['rustc', '-O', '-A', 'warnings', '-C', 'overflow-checks=on', '-o', os.path.join(tmp, z), z + '.rs'], check=True)
        def rust(z, *a): r = subprocess.run([os.path.join(tmp, z)] + [str(q) for q in a], capture_output=True, text=True); return r.stdout if r.returncode == 0 else 'ERROR'
        a = rust('U2_check', 'self'); report('400 graphs' in a, 'self test of the Rust program')
        a = rust('U2_check', 'exh', 7); report('n=7' in a and a.count('failures 0') == 7 and 'FAIL' not in a, 'Theorem 4 for all connected simple planar graphs with at most 7 vertices')
        a = rust('U2_check', 'rand', 300, seed % 10 ** 6); report(a.count('failures 0') == 4 and 'FAIL' not in a, 'Theorem 4 on 1200 random planar graphs, some of them not connected')
        a = rust('U2_check', 'thm3', 1000); report('failures 0' in a, 'Theorem 1 on 1000 weighted graphs that are not planar')
        a = rust('U5_check', 'recipe'); report(all(z in a for z in ('for 1 (', 'for 13 (', 'for 207 (')) and 'PROBLEM' not in a, "Theorem 3: a graph G' (for p = 5, with Y) for all 221 connected simple graphs with at most 7 vertices that are not planar")
        a = rust('U6_tests', 'small', 7, 1); report('failures {}' in a and not [l for l in a.splitlines() if l.strip().startswith('planar') and ('failures {}' not in l or 'Corollary-2 failures 0' not in l)] and 'connected planar 646' in a, 'third set: Theorem 4 for the simple planar graphs with at most 7 vertices, with weights 1 and with random weights')
        a = rust('U6_tests', 'k33', 14); report('((14, true), 9)' in a and '((12, false), 24)' in a and '((14, false), 126)' in a and 'true), ' in a and a.count(', true), ') == 1, 'Example 6.4: Y is the only violation with at most 14 edges among the changes of K_{3,3}')
        a = rust('U6_tests_b', 'prop7', 1000, seed % 1000); report('failures 0' in a and 'tested 1000' in a, 'Proposition 7.1 on 1000 graphs with power series as weights')
        dr = os.path.join(tmp, 'drawings.txt'); open(dr, 'w').write(run('U9_draw.py', '400').stdout)
        a = rust('U9_check', 'local', 0); report('all 358549 words' in a and a.count('failures 0') == 3, 'Lemma 8.2 for n <= 6, Lemma 8.3 for all 358549 words of length at most 8, Lemma 9.2 with random maps')
        a = rust('U9_check', 'random', 15); report('FAILURES 0' in a, 'Propositions 8.4, 9.3 and 9.4 and Theorem 4 on random drawings, 15 seconds')
        a = rust('U9_check', 'file', 15, dr); report('FAILURES 0' in a, 'the same on drawings made from given plane graphs')
        a = rust('U9_check', 'theorem', 15, dr); report('FAILURES 0' in a, 'Theorem 4 over eleven finite rings, 15 seconds')
        rc = ['rustc', '-O', '--edition', '2021', '-A', 'warnings', '-C', 'overflow-checks=on', '--out-dir', tmp]
        subprocess.run(rc + ['--crate-type', 'rlib', '--crate-name', 'u10', 'U10_rust/src/lib.rs'], check=True)
        subprocess.run(rc + ['--extern', 'u10=' + os.path.join(tmp, 'libu10.rlib'), 'U10_rust/src/bin/small.rs'], check=True)
        for z, m in (('U10_g6.g6', 20000), ('U10_g7.g6', 20000)):
            a = rust('small', z, m); u = [l for l in a.split('not reducible:')[0].splitlines() if 'Theorem B fails' in l]
            report(len(u) == 1 and not u[0].strip('] \n').split('[')[1].replace('0', '').replace(',', '').strip() and 'undecided: by b [0, 0, 0, 0, 0, 0, 0, 0, 0]' in a, 'Theorem 6 for all Delta-Y-reducible connected simple graphs with %s vertices' % z[5])
else:
    print('SKIP  rustc is not installed')
print('%d failures, %.0f seconds' % (failures, time.time() - start)); sys.exit(failures > 0)
