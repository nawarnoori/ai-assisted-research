"""More checks of the paper, started by verify.py. They were written for an independent reading of the paper.
Only the state sum, the homology and the formula for torus links are taken from verify.py. The code for the exterior algebra is separate:
an element is a dictionary {mask: list of the coefficients of x^0, ..., x^(K-1)}."""
import itertools
import os
import random
from fractions import Fraction
from math import comb

V = None                                    # the module verify.py, set by run()
folder = os.path.dirname(os.path.abspath(__file__))


def say(name, ok, detail=""):
    V.report(name, ok, detail)


# ---------- power series in x, cut off at x^K
def pmul(a, b, K):
    r = [0] * K
    for i, u in enumerate(a):
        if u:
            for k in range(K - i):
                r[i + k] += u * b[k]
    return r
def ser(K, *c): return (list(c) + [0] * K)[:K]
def t_(K): return ser(K, -1, 1)
def tinv(K): return [-1] * K

# ---------- vectors of the exterior algebra: {mask: series}
def bits(m): return [i for i in range(m.bit_length()) if m >> i & 1]
def sgn_insert(m, i): return -1 if bin(m & ((1 << i) - 1)).count("1") & 1 else 1
def h_op(i, v, K):
    """Gamma_i straight from formula (8): e_i -> t w_i, e_(i+1) -> w_i, 1 and e_i e_(i+1) -> 0"""
    r = {}
    for m, c in v.items():
        two = m >> i & 3
        if two in (0, 3): continue
        c2 = pmul(c, t_(K), K) if two == 1 else c
        base = m & ~(3 << i)
        for z in (1, 2):
            k = base | z << i
            r[k] = [a + b for a, b in zip(r.get(k, [0] * K), c2)]
    return r
def S_op(i, e, v, K):
    hv = h_op(i, v, K)
    f = ser(K, -1) if e > 0 else [-a for a in tinv(K)]
    r = {m: list(c) for m, c in v.items()}
    for m, c in hv.items():
        c = pmul(c, f, K)
        r[m] = [a + b for a, b in zip(r.get(m, [0] * K), c)]
    return {m: c for m, c in r.items() if any(c)}
def apply_word(word, v, K):
    """letters +-1..; products act from right to left"""
    for g in reversed(word):
        v = S_op(abs(g) - 1, 1 if g > 0 else -1, v, K)
    return v

# ---------- integer matrices b0
def b0(word, n):
    cols = [[int(r == c) for r in range(n)] for c in range(n)]
    for y in cols:
        for g in reversed(word):
            i = abs(g) - 1
            d = y[i + 1] - y[i]                      # <w_i, y>
            s = 1 if g > 0 else -1
            y[i] -= s * d; y[i + 1] -= s * d
    return cols                                      # columns
def det(M):
    M = [[Fraction(a) for a in r] for r in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None: return 0
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            q = M[r][c] / M[c][c]
            if q: M[r] = [a - q * b for a, b in zip(M[r], M[c])]
    return int(d)
def Lam(cols, m, n):
    """Lambda(b) applied to e_m, by minors"""
    B = bits(m); r = {}
    for rows in itertools.combinations(range(n), len(B)):
        d = det([[cols[c][q] for c in B] for q in rows]) if B else 1
        if d: r[sum(1 << q for q in rows)] = d
    return r

def normal(columns, n, K):
    """columns: {Q: {P: series}}. Coefficients of e_P iota_Q, found for growing |Q|."""
    out = {}
    for Q in sorted(range(1 << n), key=lambda m: bin(m).count("1")):
        rest = {P: list(c) for P, c in columns.get(Q, {}).items()}
        for (P, q), c in out.items():
            if q & ~Q: continue
            m, s = Q, 1
            for i in bits(q):                        # iota_{q_a}...iota_{q_1}: smallest index first
                s *= sgn_insert(m, i); m ^= 1 << i
            if P & m: continue
            k, z = m, s
            for i in reversed(bits(P)):
                z *= sgn_insert(k, i); k |= 1 << i
            rest[k] = [a - z * b for a, b in zip(rest.get(k, [0] * K), c)]
        for P, c in rest.items():
            if any(c): out[P, Q] = c
    return out

def check_trace():
    ok, count = True, 0
    for _ in range(120):
        n = random.choice([2, 3, 4, 5])
        w = [random.choice([1, -1]) * random.randint(1, n - 1) for _ in range(random.randint(1, 12))]
        K = 10
        tot = [0] * K
        for A in range(0, 1 << n, 2):
            c = apply_word(w, {A: ser(K, 1)}, K).get(A)
            if c:
                for _ in range(bin(A).count("1")): c = pmul(c, t_(K), K)
                tot = [a + b for a, b in zip(tot, c)]
        ends = V.nested_ends(n)
        P = V.jones(ends, [(abs(g) - 1, 1 if g > 0 else -1) for g in w], ends)
        c = V.expansion(P, K)
        good = False
        for i in range(-60, 61):
            z = c
            # multiply by t^i through binomial series
            f = [(-1) ** i * (-1) ** k * (comb(i, k) if i >= 0 else (-1) ** k * comb(-i + k - 1, k)) for k in range(K)]
            z = pmul(c, f, K)
            if z == tot or [-a for a in z] == tot: good = True; break
        ok &= good; count += 1
    say("Lemma 4.1(a): trace formula against the state sum, modulo x^10", ok, "%d closed braids on 2 to 5 strands" % count)

def F_columns(w, n, K):
    """F_beta = S_beta Lambda(b0(beta))^(-1), as columns"""
    inv = b0([-g for g in reversed(w)], n)
    out = {}
    for Q in range(1 << n):
        v = {m: ser(K, d) for m, d in Lam(inv, Q, n).items()}
        out[Q] = apply_word(w, v, K)
    return out
def in_F(nf, K): return all(bin(Q).count("1") <= 2 * k for (P, Q), c in nf.items() for k in range(K) if c[k])

def check_F():
    K, ok = 5, True
    for n in (2, 3, 4):
        for i in range(1, n):
            for e in (1, -1):
                ok &= in_F(normal(F_columns([e * i], n, K), n, K), K)
    say("Lemma 10.1(c): F for one letter lies in the ring (pairs <= 2k), n = 2,3,4, modulo x^5", ok)
    # b_i^(+-1) = (1+N) b_i^0^(+-1), N(f) = y psi(f) w_i with y divisible by x
    ok = True
    for e in (1, -1):
        for c in range(2):
            # b(f) = f - phi(f) w; inverse f - t^-1 phi(f) w; phi = (t, 1)
            phi = [t_(K), ser(K, 1)][c]
            coef = phi if e > 0 else pmul(phi, tinv(K), K)
            diff = [-a for a in coef]
            const = [diff[0]] + [0] * (K - 1)
            rest = [a - b for a, b in zip(diff, const)]
            want = {(1, 0): ser(K, 0, -1), (1, 1): ser(K), (-1, 0): ser(K), (-1, 1): [0] + [1] * (K - 1)}[e, c]
            ok &= rest == want
    say("Lemma 10.1(c): the two displayed formulas for b_i and its inverse", ok)
    ok, tests = True, 0
    for _ in range(40):
        n = random.choice([3, 4])
        w = [random.choice([1, -1]) * random.randint(1, n - 1) for _ in range(random.randint(2, 9))]
        cols = F_columns(w, n, K)
        nf = normal(cols, n, K)
        ok &= in_F(nf, K) and all(c[0] == (1 if P == Q == 0 else 0) for (P, Q), c in nf.items())
        # inverse: Lambda(b0) S^(-1)
        winv = [-g for g in reversed(w)]
        B = b0(w, n)
        invcols = {}
        L = {m: Lam(B, m, n) for m in range(1 << n)}
        for Q in range(1 << n):
            r = {}
            for m, c in apply_word(winv, {Q: ser(K, 1)}, K).items():
                for k, d in L[m].items():
                    r[k] = [a + d * b for a, b in zip(r.get(k, [0] * K), c)]
            invcols[Q] = r
        ok &= in_F(normal(invcols, n, K), K); tests += 1
    say("Lemma 10.1(c): F and its inverse for longer words", ok, "%d words, n = 3, 4" % tests)

# ---------- exterior algebra of M + M*, masks with 2n bits
def wedge(a, b, mod=None):
    r = {}
    for m, u in a.items():
        for k, v in b.items():
            if m & k: continue
            s, q = 0, m >> 1
            while q:
                s += bin(q & k).count("1"); q >>= 1
            r[m | k] = r.get(m | k, 0) + (-u * v if s & 1 else u * v)
    if mod: r = {m: v % mod for m, v in r.items()}
    return {m: v for m, v in r.items() if v}
def plus(*xs):
    r = {}
    for c, a in xs:
        for m, v in a.items(): r[m] = r.get(m, 0) + c * v
    return {m: v for m, v in r.items() if v}
def form(u, v, n):
    """<u, v> for u in W: u = sum a_i w_i, <w_i, y> = y_(i+1) - y_i"""
    a, run = [], 0
    for i in range(n - 1):
        run = u[i] - run; a.append(run)
    assert a[-1] == u[n - 1]
    return sum(a[i] * (v[i + 1] - v[i]) for i in range(n - 1))
def theta(basis, n):
    """basis = [(a, b), ...] symplectic"""
    vec = lambda y: {1 << i: c for i, c in enumerate(y) if c}
    dual = lambda u, s: {1 << (n + i): s * form(u, [int(q == i) for q in range(n)], n) for i in range(n) if form(u, [int(q == i) for q in range(n)], n)}
    h = plus(*[(1, wedge(vec(a), dual(b, -1))) for a, b in basis], *[(1, wedge(vec(b), dual(a, 1))) for a, b in basis])
    e = plus(*[(1, wedge(vec(a), vec(b))) for a, b in basis])
    f = plus(*[(1, wedge(dual(a, 1), dual(b, -1))) for a, b in basis])
    return plus((2, wedge(h, h)), (8, wedge(e, f)))
def std_basis(n, l=0):
    w = lambda i: [int(q in (i + l, i + l + 1)) for q in range(n)]
    ad = lambda a, b: [x + y for x, y in zip(a, b)]
    return [(w(0), w(1)), (ad(w(0), w(2)), w(3))]
def symbol(nf, n, k):
    r = {}
    for (P, Q), c in nf.items():
        q = bin(Q).count("1")
        if q == 2 * k and c[k]:
            r[P | Q << n] = c[k] * (-1) ** (q * (q - 1) // 2)      # e_P ^ (q_a* ... q_1*)
    return r
C5 = [1, 2, 3, 4] * 10
def check_block():
    n, K = 5, 3
    cols = {Q: apply_word(C5, {Q: ser(K, 1)}, K) for Q in range(1 << n)}
    nf = normal(cols, n, K)
    th = theta(std_basis(5), 5)
    ok = in_F(nf, K) and symbol(nf, n, 1) == th and plus((2, symbol(nf, n, 2))) == wedge(th, th) and not wedge(wedge(th, th), th)
    say("Lemma 12.1 with separate code", ok, "%d terms in Theta" % len(th))
    # independence of the symplectic basis, and g Theta_U = Theta_g(U)
    ok = True
    for _ in range(30):
        bs = [list(map(list, p)) for p in std_basis(5)]
        for _ in range(6):                    # random transvections inside U
            v = [0] * 5
            for p in bs:
                for y in p:
                    c = random.randint(-1, 1); v = [a + c * b for a, b in zip(v, y)]
            T = lambda y: [a - form(v, y, 5) * b for a, b in zip(y, v)]
            bs = [(T(a), T(b)) for a, b in bs]
        assert all(form(a, b, 5) == 1 for a, b in bs)
        ok &= theta(bs, 5) == th
    say("Section 10.2: Theta_U is the same for 30 random symplectic bases of W_5", ok)
def check_top(cases):
    ok, nonzero = True, 0
    for _ in range(cases):
        n, j, K = 7, 3, 4
        word, total = [], {}
        for _ in range(random.choice([2, 3, 3])):
            g = [random.choice([1, -1]) * random.randint(1, 6) for _ in range(random.randint(2, 7))]
            l, e = random.randint(0, 2), random.choice([1, 1, -1])
            c = [i + l for i in C5]
            if e < 0: c = [-i for i in reversed(c)]
            word += g + c + [-i for i in reversed(g)]
            B = b0(g, n)
            act = lambda y: [sum(B[c][r] * y[c] for c in range(n)) for r in range(n)]
            total = plus((1, total), (e, theta([(act(a), act(b)) for a, b in std_basis(n, l)], n)))
        # top part of exp(total) = total^3/6, read at e_2..e_7 and e_2*..e_7*
        full = (sum(1 << i for i in range(1, 7))) | (sum(1 << (n + i) for i in range(1, 7)))
        sq = wedge(total, total); top = wedge(sq, total).get(full, 0)
        assert top % 6 == 0
        ends = V.nested_ends(n)
        P = V.jones(ends, [(abs(g) - 1, 1 if g > 0 else -1) for g in word], ends)
        c = V.expansion(P, 4)
        H = [a for a in V.homology(ends, [(abs(g) - 1, 1 if g > 0 else -1) for g in word], ends) if a != 1]
        ok &= c[:3] == [0, 0, 0] and abs(c[3]) == abs(top // 6) and H == [0] * 6
        nonzero += c[3] != 0
    say("Proposition 12.2 on 7 strands against the state sum, over Z", ok, "%d braids, %d with c_3 not 0" % (cases, nonzero))

# ---------- the group generated by T_w1..T_w2j modulo q
def group_order(r, q, tries=60):
    form_ = lambda a, b: sum(a[i] * b[i + 1] - a[i + 1] * b[i] for i in range(r - 1)) % q      # in the basis w_i
    I = tuple(tuple(int(a == b) for a in range(r)) for b in range(r))                       # images of the basis vectors
    def T(i):
        w = tuple(int(a == i) for a in range(r))
        return tuple(tuple((y[a] - form_(w, y) * w[a]) % q for a in range(r)) for y in I)
    def app(M, y): return tuple(sum(y[c] * M[c][a] for c in range(r)) % q for a in range(r))
    def mul(M, N): return tuple(app(M, y) for y in N)                                         # M after N
    def inv(M):
        X, P = M, I
        while X != I: P, X = X, mul(X, M)
        return P
    gens, order, sizes = [T(i) for i in range(r)], 1, []
    for level in range(r):
        base = I[level]
        orbit, queue = {base: I}, [base]
        for y in queue:
            for g in gens:
                z = app(g, y)
                if z not in orbit: orbit[z] = mul(g, orbit[y]); queue.append(z)
        order *= len(orbit); sizes.append(len(orbit))
        new = []
        X = I
        for _ in range(tries):
            for _ in range(12): X = mul(random.choice(gens), X)
            s = mul(inv(orbit[app(X, base)]), X)
            if s != I and s not in new: new.append(s)
        gens = new[:12] or [I]
    return order, sizes
def sp_order(r, q3):            # |Sp(r, Z/3^k)|, q3 = k
    g = r // 2; o = 3 ** (g * g)
    for i in range(1, g + 1): o *= 9 ** i - 1
    return o * 3 ** ((q3 - 1) * g * (2 * g + 1))
def check_sp():
    for r in (2, 4, 6):
        o, sizes = group_order(r, 9) if r < 6 else (None, None)
        if o: say("Lemma 13.1: order of the group generated by the T_w_i in Sp(%d, Z/9)" % r, o == sp_order(r, 2), "%d, orbit sizes %s" % (o, sizes))
    o, s = group_order(6, 3)
    say("Lemma 13.1 modulo 3 only, Sp(6, Z/3)", o == sp_order(6, 1), "%d, %s" % (o, s))

# ---------- other cheap tests
def check_minors(cases):
    """Lemma 4.3 directly: the coefficient C_j of tr(S_beta) lies in the ideal of the minors of size n-1-2j of N"""
    ok, strong = True, 0
    for index in range(cases):
        n = random.choice([2, 3, 4, 5]); K = n + 1
        w = V.random_closed(n, (2, 3, 5)[index % 3], random.randint(max(1, n - 2), n))
        letters = [(i + 1) * (1 if k > 0 else -1) for i, k in w for _ in range(abs(k))]
        tot = [0] * K
        for A in range(0, 1 << n, 2):
            # verify.py applies the first letter first
            c = apply_word(list(reversed(letters)), {A: ser(K, 1)}, K).get(A)
            if c:
                for _ in range(bin(A).count("1")): c = pmul(c, t_(K), K)
                tot = [a + b for a, b in zip(tot, c)]
        B = V.burau(w, n)
        N = [[int(r == c) - B[r][c] for c in range(1, n)] for r in range(1, n)]
        H = V.smith(N, n - 1)
        for j in range(K):
            b = 1
            for h in H[:max(0, n - 1 - 2 * j)]: b *= h
            ok &= V.divides(b, tot[j]); strong += j > 0 and b != 1
    say("Lemma 4.3 directly", ok, "%d closed braids, %d conditions with j > 0" % (cases, strong))
def check_negative_moves(cases):
    ok = True
    for index in range(cases):
        p = (3, 5, 7)[index % 3]; m = random.choice([2, 3, 3, 4])
        w = V.random_word(m, p, random.randint(1, m)); place, i = random.randint(0, len(w)), random.randrange(2 * m - 1)
        w2 = w[:place] + [(i, -p)] + w[place:]
        H, H2 = V.plat_homology(m, w), V.plat_homology(m, w2); d = V.dimension(H, p)
        P, P2 = [0] * p + V.plat(m, w), V.plat(m, w2)        # the program multiplies a negative half twist by t
        size = max(len(P), len(P2)); P += [0] * (size - len(P)); P2 += [0] * (size - len(P2))
        D = [a - b for a, b in zip(P2, P)]; Q = []
        for k in range(size): Q.append(D[k] - sum((-1) ** r * Q[k - r] for r in range(1, min(p, k + 1))))
        ok &= not any(Q[max(0, size - p + 1):]) and V.dimension(H2, p) == d
        ok &= all(V.valuation(a, p) >= max(d - 1, 0) - 2 * j for j, a in enumerate(V.expansion(Q, size)))
    say("Theorem 1.4 for negative p-moves (verify.py uses only positive ones)", ok, "%d pairs" % cases)
def check_minima():
    """Theorem 1.7: the values are attained, d <= 7, from M_1, M_2, a link M_3, T(2,3) and split circles"""
    nums = [int(a) for a in open(folder + "/programs/X1_ring_3.word").read().split()]
    M = [[1], V.torus_formula(3, 2), V.torus_formula(5, 2), V.closed_braid([nums[0]] + nums[2:])[0]]
    T23 = V.strip(V.jones(V.plat_ends(2), [(1, 3)], V.plat_ends(2)))
    best = {}
    for i in range(4):
        for a in range(8 - 2 * i):
            for b in range(8 - 2 * i - a):
                P = M[i]
                for _ in range(a): P = V.multiply(P, T23)
                for _ in range(b): P = V.multiply(P, [1, 1])
                for shift in range(10):
                    for j, c in enumerate(V.expansion([0] * shift + P, 10)):
                        key = (2 * i + a + b, j); best[key] = min(best.get(key, 10 ** 9), V.valuation(c, 3))
    wrong = [(k, v, V.e3(*k)) for k, v in best.items() if v != V.e3(*k)]
    say("Theorem 1.7: every value for d <= 7, j <= 9 is attained and none is smaller", not wrong, "exceptions (d,j), seen, claimed: %s" % wrong if wrong else "")
def check_numbers():
    c = V.expansion(V.strip(V.torus_formula(8, 1)), 6)
    say("Remark 8.4: 1680, -13440, 58352", c == [0, 0, 0, 1680, -13440, 58352], str(c))
    chen = [5] + [-1, 2, 3, -4, 3] * 4
    P, H = V.closed_braid(chen); T = lambda n: V.strip(V.torus_formula(n, 1)); T23 = V.strip(V.jones(V.plat_ends(2), [(1, 3)], V.plat_ends(2)))
    m = V.multiply; L = V.level3
    got = [(V.dimension(H, 3), L(P)), L(m(P, [1, 1])), L(T(8)), L(m(T(8), [1, 1])), L(m(T(8), T23)), L(m(m(T(8), T23), T23)), L(m(T(8), T(4))), L(T(10)), L(m(T(8), T(8)))]
    say("Table 6: levels", got == [(4, 4), 5, 5, 6, 6, 7, 7, 8, 10], str(got))
    ok = True
    for k in range(1, 5):
        for n in (2, 3, 4, 5):
            if n * k * (n - 1) > 44: continue
            a, b = V.strip(V.torus(n, n * k)), V.strip(V.torus_formula(n, k))
            ok &= a in (b, b[::-1], [-x for x in b], [-x for x in b[::-1]])
    say("Equation (17) against the state sum, n <= 5", ok)


def run(verify):
    global V
    V = verify
    check_numbers()
    check_minors(400)
    check_negative_moves(1500)
    check_trace()
    check_F()
    check_block()
    check_top(25)
    check_sp()
    check_minima()
