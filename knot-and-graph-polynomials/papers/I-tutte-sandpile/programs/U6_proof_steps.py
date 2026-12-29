"""Second independent check: numerical checks of the single steps in the proofs of U4. Own code, exact arithmetic."""
import random, itertools, sys
from fractions import Fraction as Q
from math import comb, factorial
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

def comps(n, edges):
    p = list(range(n))
    def f(x):
        while p[x] != x: p[x] = p[p[x]]; x = p[x]
        return x
    k = n
    for a, b in edges:
        a, b = f(a), f(b)
        if a != b: p[a] = b; k -= 1
    return k
def subsets(n, E):
    """All edge sets with corank and nullity."""
    kG = comps(n, E)
    for mask in range(1 << len(E)):
        A = [i for i in range(len(E)) if mask >> i & 1]
        k = comps(n, [E[i] for i in A])
        yield A, k - kG, len(A) - n + k
def smith(M):
    M = [list(r) for r in M]; n = len(M); d = []
    for s in range(n):
        while True:
            c = [(abs(M[i][j]), i, j) for i in range(s, n) for j in range(s, n) if M[i][j]]
            if not c: return d + [0] * (n - s)
            _, i, j = min(c); M[s], M[i] = M[i], M[s]
            for r in M: r[s], r[j] = r[j], r[s]
            v = M[s][s]
            for i in range(s + 1, n):
                q = M[i][s] // v
                for j in range(s, n): M[i][j] -= q * M[s][j]
            for j in range(s + 1, n):
                q = M[s][j] // v
                for i in range(s, n): M[i][j] -= q * M[i][s]
            if any(M[i][s] or M[s][i] for i in range(s + 1, n)): continue
            b = [i for i in range(s + 1, n) for j in range(s + 1, n) if M[i][j] % v]
            if b:
                for j in range(s, n): M[s][j] += M[b[0]][j]
                continue
            d.append(abs(v)); break
    return d
def lap(n, E, w):
    L = [[0] * n for _ in range(n)]
    for (a, b), x in zip(E, w):
        if a != b: L[a][a] += x; L[b][b] += x; L[a][b] -= x; L[b][a] -= x
    return [r[1:] for r in L[1:]]
def det(M):
    M = [[Q(x) for x in r] for r in M]; n = len(M); d = Q(1)
    for c in range(n):
        i = next((i for i in range(c, n) if M[i][c]), None)
        if i is None: return Q(0)
        if i != c: M[c], M[i] = M[i], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            q = M[i][c] / M[c][c]
            if q:
                for j in range(c, n): M[i][j] -= q * M[c][j]
    return d
def fitt(h, k):
    p = 1
    for x in h[:max(len(h) - k, 0)]: p *= x
    return p
def inside(x, f): return x == 0 if f == 0 else x % f == 0
def val(x, p, top):
    if x % p ** top == 0: return top
    v = 0
    while x % p == 0: x //= p; v += 1
    return v

# ---- braids: word is a list of i in 1..n-1, first entry = lowest crossing
def tait(n, word, parity):
    """Regions of the closed braid whose gap has the given parity, and one edge (start, end) for each crossing.
    In an unshaded gap the edge runs from left to right, in a shaded gap from below to above."""
    cnt = [word.count(i) for i in range(n + 1)]
    ids = {}
    def reg(g, h): return ids.setdefault((g, h % cnt[g] if 0 < g < n else 0), len(ids))
    pos = [0] * (n + 1); E = []
    for i in word:
        if i % 2 == parity: E.append((reg(i, pos[i]), reg(i, pos[i] + 1)))
        else: E.append((reg(i - 1, pos[i - 1]), reg(i + 1, pos[i + 1])))
        pos[i] += 1
    return len(ids), E
def rand_word(n, L):
    w = list(range(1, n)) + [random.randrange(1, n) for _ in range(L - n + 1)]
    random.shuffle(w); return w
def trace(n, word, g, t):
    """tr of the product of 1 + g h_i on the exterior algebra; lowest crossing acts first."""
    tot = Q(0)
    for A in range(0, 1 << n, 2):            # strand 1 is bit 0 and stays empty
        v = {A: Q(1)}
        for i, y in zip(word, g):
            a, b = 1 << (i - 1), 1 << i; nv = dict(v)
            for S, c in v.items():
                if bool(S & a) != bool(S & b):
                    base = S & ~(a | b); f = c * y * (t if S & a else 1)
                    for z in (a, b): nv[base | z] = nv.get(base | z, 0) + f
            v = nv
        tot += t ** bin(A).count('1') * v.get(A, 0)
    return tot
def part_trace(N):
    ok = 0
    for _ in range(N):
        n = random.randrange(2, 6); word = rand_word(n, random.randrange(n - 1, 10)); par = random.randrange(2)
        V, E = tait(n, word, par); t = Q(random.choice([-7, -3, -2, 2, 3, 5]), random.choice([1, 11, 13])); x = t + 1
        w = [Q(random.choice([-5, -3, -2, -1, 1, 2, 3, 4, 7]), random.choice([1, 3, 4])) for _ in word]
        g = [1 / (t * y) if i % 2 == par else y for i, y in zip(word, w)]
        F = Q(0)
        for A, c, m in subsets(V, E):
            y = Q(1)
            for i in A: y *= w[i]
            F += y * t ** (-c) * x ** (c + m)
        S = sum(i % 2 == par for i in word); r = V - 1; e = n - 1 + r - S
        lhs = trace(n, word, g, t)
        for i, y in zip(word, w):
            if i % 2 == par: lhs *= y
        assert comps(V, E) == 1 and e % 2 == 0 and lhs == t ** (e // 2) * F, (n, word, par)
        ok += 1
    print(f"4.3 trace identity with sign +1 and exponent (n-1+r-S)/2: {ok} random weighted braids, all equal")
def part_coker(N):
    hist = {}
    for _ in range(N):
        n = random.randrange(3, 8); word = rand_word(n, random.randrange(n, 22)); par = random.randrange(2); p = random.choice([2, 3, 5]); k = 6; mod = p ** k
        V, E = tait(n, word, par); w = [random.choice([-1, 1]) * random.choice([y for y in range(1, 3 * p) if y % p]) for _ in word]
        M = [[int(i == j) for j in range(n)] for i in range(n)]
        for i, y in zip(word, w):           # both y_i and y_{i+1} change by g (y_{i+1} - y_i), g = w or -1/w
            g = -pow(y, -1, mod) if i % 2 == par else y
            d = [(M[i][j] - M[i - 1][j]) * g for j in range(n)]
            M[i - 1] = [(a + b) % mod for a, b in zip(M[i - 1], d)]; M[i] = [(a + b) % mod for a, b in zip(M[i], d)]
        Nm = [[(int(i == j) - M[i][j]) for j in range(1, n)] for i in range(1, n)]
        a = sorted(val(z, p, k) for z in smith(Nm)); b = sorted(val(z, p, k) for z in smith(lap(V, E, w)))
        a = [z for z in a if z]; b = [z for z in b if z]
        assert a == b, (n, word, w, a, b); hist[len(a)] = hist.get(len(a), 0) + 1
    print(f"4.4 coker N = coker L_0 at p, modulo p^6: {N} weighted braids equal; number of generators: {dict(sorted(hist.items()))}")
def part_prop7(N):
    J = 4; st = [0] * 4; done = 0
    mul = lambda a, b: [sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(J)]
    while done < N:
        n = random.randrange(3, 7); word = rand_word(n, random.randrange(n + 2, 12)); par = random.randrange(2); p = random.choice([2, 2, 3])
        V, E = tait(n, word, par)
        if V < 4: continue
        un = [y for y in range(-2 * p, 2 * p) if y % p]; best = None
        for _ in range(40):
            w0 = [random.choice(un) for _ in word]; h = smith(lap(V, E, w0)); d = sum(z % p == 0 for z in h)
            if best is None or d > best[0]: best = (d, w0, h)
        d, w0, h = best
        w = [[y] + [random.randrange(-4, 5) for _ in range(J - 1)] for y in w0]
        inv = [1, 0, 0, 0]                    # 1/t = -(1 + x + x^2 + ...)
        F = [0] * J
        for A, c, m in subsets(V, E):
            if c + m >= J: continue
            y = [1, 0, 0, 0]
            for i in A: y = mul(y, w[i])
            for _ in range(c): y = mul(y, [-1] * J)
            for j in range(J - c - m): F[j + c + m] += y[j]
        for j in range(J):
            f = fitt(h, 2 * j); v = 40 if f == 0 else val(f, p, 40)
            if j: st[j] += v > 0
            assert F[j] == 0 if v == 40 else F[j] % p ** v == 0, (E, w, j)
        done += 1
    print(f"Proposition 7 with power series weights whose constant terms are prime to p, coefficients up to x^3: {N} graphs, no failure; p | Fitt_2, Fitt_4, Fitt_6 in {st[1:]}")
def part_moves(N):
    for _ in range(N):
        n = random.randrange(2, 5); E = [(random.randrange(n), random.randrange(n)) for _ in range(random.randrange(n, 8))]
        if comps(n, E) > 1: continue
        t = Q(random.choice([2, 3, 5, -3]), 7); x = t + 1; w = [Q(random.randrange(-4, 5) or 1) for _ in E]
        def F(n, E, w):
            s = Q(0)
            for A, c, m in subsets(n, E):
                y = Q(1)
                for i in A: y *= w[i]
                s += y * t ** (-c) * x ** (c + m)
            return s
        f = F(n, E, w); a, b = random.randrange(n), random.randrange(n)
        assert F(n, E + [(a, b)] * 2, w + [1 / (1 - x), Q(-1)]) == f
        # split vertex a into a and n, with the new vertex n+1; the ends of the edges at a are divided at random
        sp = lambda z: n if z == a and random.random() < .5 else z
        E2 = [(sp(u), sp(v)) for u, v in E] + [(a, n + 1), (n, n + 1)]
        assert F(n + 2, E2, w + [1 / (1 - x), Q(-1)]) == f / t
        wi = [int(y) for y in w]
        assert [z for z in smith(lap(n, E, wi)) if z != 1] == [z for z in smith(lap(n + 2, E2, wi + [1, -1])) if z != 1]
        lam = Q(3, 5); i = random.randrange(len(E)); W = w[i]; old = list(w); old[i] = lam * W
        assert F(n, E, old) == F(n, E + [E[i]], [lam if j == i else y for j, y in enumerate(old)] + [lam * (W - 1) / (1 + lam * x)])
    print(f"4.2 both Reidemeister moves (F and the group) and 4.6 the replacement by two parallel edges: {N} random graphs, exact equality")
def part_forest(N):
    for _ in range(N):
        n = random.randrange(2, 6); E = [(random.randrange(n), random.randrange(n)) for _ in range(random.randrange(n, 9))]
        if comps(n, E) > 1: continue
        w = [random.randrange(-3, 4) for _ in E]; L = lap(n, E, w); want = {}
        for A, c, m in subsets(n, E):
            if m == 0:
                y = 1
                for i in A: y *= w[i]
                want[c] = want.get(c, 0) + y
        good = [i for i, (a, b) in enumerate(E) if a != b and a and b]; got = {}
        for k in range(len(good) + 1):
            for M in itertools.combinations(good, k):
                vs = [v for i in M for v in E[i]]
                if len(set(vs)) < 2 * k: continue
                y = (-1) ** k
                for i in M: y *= w[i]
                rest = [v for v in range(1, n) if v not in vs]
                for q in range(len(rest) + 1):
                    for I in itertools.combinations(rest, q):
                        keep = [v - 1 for v in rest if v not in I]
                        got[k + q] = got.get(k + q, 0) + y * det([[L[a][b] for b in keep] for a in keep])
        assert all(got.get(c, 0) == want.get(c, 0) for c in range(n)), (E, w)
    print(f"Section 3, Step 1, exact formula with loops, multiple edges, weights 0 and negative: {N} random graphs, equal")
def part_prop6(N):
    st = [0, 0]
    for _ in range(N):
        n = random.randrange(2, 7); word = rand_word(n, random.randrange(n, 12)); w = [random.choice([-1, 1]) for _ in word]
        V0, E0 = tait(n, word, 0); V1, E1 = tait(n, word, 1)
        h0 = smith(lap(V0, E0, w)); h1 = smith(lap(V1, E1, w)); assert [z for z in h0 if z != 1] == [z for z in h1 if z != 1]
        def Nc(V, E):
            r = {}
            for A, c, m in subsets(V, E):
                y = 1
                for i in A: y *= w[i]
                r[c, m] = r.get((c, m), 0) + y
            return r
        a, b = Nc(V0, E0), Nc(V1, E1); s = 1
        for y in w: s *= y
        assert all(a[c, m] == s * b.get((m, c), 0) for c, m in a)
        for (c, m), y in a.items(): assert inside(y, fitt(h0, 2 * (c + m)))
        st[0] += fitt(h0, 2) != 1; st[1] += fitt(h0, 4) != 1
    print(f"Proposition 6 with signs: {N} plane graphs and duals, groups isomorphic, counts dual up to the common sign; Fitt_2, Fitt_4 != Z in {st}")
def part_thm4():
    for p in (5, 7, 11, 13, 17, 19, 23):
        h = smith([[p - 1 if i == j else -1 for j in range(p - 1)] for i in range(p - 1)])
        assert h == [1] + [p] * (p - 2)
        C = {(1, 0): 1}                       # connected labelled graphs with v vertices and e edges
        def conn(v, e):
            if e < v - 1 or e > comb(v, 2): return 0
            if (v, e) not in C:
                s = comb(comb(v, 2), e)
                for k in range(1, v):
                    for f in range(k - 1, min(e, comb(k, 2), k) + 1 if False else min(e, comb(k, 2)) + 1):
                        z = conn(k, f)
                        if z: s -= comb(v - 1, k - 1) * z * comb(comb(v - k, 2), e - f)
                C[v, e] = s
            return C[v, e]
        uni = conn(p, p); tree = conn(p, p - 1); assert tree == p ** (p - 2)
        two = sum(comb(p - 1, k - 1) * k ** (k - 2 if k > 1 else 0) * (p - k) ** (p - k - 2 if p - k > 1 else 0) for k in range(1, p))
        ff = lambda k: factorial(p) // factorial(p - k)
        assert uni == sum(ff(k) * p ** (p - k - 1) for k in range(3, p)) // 2 + factorial(p - 1) // 2
        c1 = uni - two; assert uni % p == c1 % p == (p - 1) // 2 and two % p ** (p - 4) == 0
        print(f"Theorem 4, p={p}: K=(Z/p)^{p-2}, N[0,1]={uni}, N[0,1] = c_1 = {(p-1)//2} mod p, p^(p-4) | N[1,0]")
def rank(M):
    M = [[Q(x) for x in r] for r in M]; r = 0
    for c in range(len(M[0]) if M else 0):
        i = next((i for i in range(r, len(M)) if M[i][c]), None)
        if i is None: continue
        M[r], M[i] = M[i], M[r]
        for i in range(r + 1, len(M)):
            q = M[i][c] / M[r][c]
            if q: M[i] = [a - q * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
def part_matroid():
    B = [[1, 1, 0, 0, 1], [1, 1, 1, 0, 0], [0, 1, 1, 1, 0], [0, 0, 1, 1, 1], [1, 0, 0, 1, 1]]
    sg = None                                 # find signs that make [I|B] totally unimodular
    base = [[-1, 1, 0, 0, 1], [1, -1, 1, 0, 0], [0, 1, -1, 1, 0], [0, 0, 1, -1, 1], [1, 0, 0, 1, -1]]
    M = [[int(i == j) for j in range(5)] + base[i] for i in range(5)]
    assert all(abs(det([[base[i][j] for j in c] for i in r])) <= 1 for k in range(1, 6) for r in itertools.combinations(range(5), k) for c in itertools.combinations(range(5), k))
    def coeffs(M):
        r = len(M); n = len(M[0]); N = {}
        for mask in range(1 << n):
            A = [j for j in range(n) if mask >> j & 1]; q = rank([[row[j] for j in A] for row in M]) if A else 0
            N[r - q, len(A) - q] = N.get((r - q, len(A) - q), 0) + 1
        return N, smith([[sum(a * b for a, b in zip(u, v)) for v in M] for u in M])
    N, h = coeffs(M); print("R_10 (matrix [I|A] checked to be totally unimodular):", h, "N00,N10,N01 =", N[0, 0], N[1, 0], N[0, 1], "c_1 =", N[0, 1] - N[1, 0])
    # dual of M(K5): cycle space basis of K5 from the star at vertex 0
    E = [(0, i) for i in range(1, 5)] + [(i, j) for i in range(1, 5) for j in range(i + 1, 5)]
    C = [[(1 if e == (0, i) else -1 if e == (0, j) else 0) for e in E[:4]] + [int(e == (i, j)) for e in E[4:]] for i, j in E[4:]]
    N, h = coeffs(C); print("dual of M(K_5):", h, "N00,N10,N01 =", N[0, 0], N[1, 0], N[0, 1])
part_trace(1500); part_moves(1500); part_coker(6000); part_prop7(400); part_forest(1500); part_prop6(400); part_thm4(); part_matroid()
