"""Checks of Propositions 6.4 and 7.3 and of Theorems 1.11 and 1.12 with Appendix A, started by verify.py (needs numpy).
The series tr(S_beta) of a closed braid is computed from formulas (8) and (12) on the exterior algebra, cut off at x^ORDER, modulo a power of a prime.
For the exponent m of a letter sigma_i^m the program uses S_i^m = 1 - Phi_m Gamma_i (Lemma A.1). Valuations up to CAP - 1 are exact."""
import os
import random
from math import comb, factorial

import numpy as np

V = None                                    # the module verify.py, set by run()
ORDER = 9
CAP = {2: 18, 3: 12, 5: 8, 7: 7}
folder = os.path.dirname(os.path.abspath(__file__))


def phi_series(m, M):
    """Phi_m = (1 - (1-x)^m)/x modulo M, for every integer m"""
    c, out = 1, []
    for a in range(ORDER):
        c = c * (m - a) // (a + 1)                  # the binomial coefficient of m and a+1
        out.append((-1) ** a * c % M)
    return out


def series_mul(a, b, M):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) % M for k in range(ORDER)]


def convolve(A, s, M):
    out = np.zeros_like(A)
    for i, c in enumerate(s):
        if c:
            out[..., i:] = (out[..., i:] + c * A[..., :ORDER - i]) % M
    return out


def braid_series(word, n, M):
    """tr(S_beta) for a word of letters (i, m), i from 0, m any integer; the rightmost letter acts first"""
    size = 1 << n
    columns = [c for c in range(size) if not c & 1]                     # the sets without strand 1
    A = np.zeros((size, len(columns), ORDER), dtype=np.int64)
    A[columns, range(len(columns)), 0] = 1
    masks = np.arange(size)
    minus = [(M - 1) % M, 1]
    for i, m in reversed(word):
        left = masks[(masks >> i & 3) == 1]                             # e_i without e_(i+1)
        right = left ^ (3 << i)
        value = (convolve(A[left], minus, M) + A[right]) % M            # Gamma_i: e_i -> t w_i, e_(i+1) -> w_i
        value = convolve(value, phi_series(m, M), M)
        A[left] = (A[left] - value) % M
        A[right] = (A[right] - value) % M
    total = [0] * ORDER
    for k, c in enumerate(columns):
        s = np.array(A[c, k:k + 1])
        for _ in range(bin(c).count("1")):
            s = convolve(s, minus, M)
        total = [(u + int(v)) % M for u, v in zip(total, s[0])]
    return total


def two_strands(m, M):
    """the series x + (1-x) Phi_m of Lemma A.3"""
    s = series_mul([1, M - 1] + [0] * (ORDER - 2), phi_series(m, M), M)
    s[1] = (s[1] + 1) % M
    return s


def val(c, p):
    c %= p ** CAP[p]
    return CAP[p] if c == 0 else V.valuation(c, p)


def v(h, p):
    return CAP[p] if h == 0 else min(CAP[p], V.valuation(h, p))


def times_t(s, M):
    return [((s[i - 1] if i else 0) - s[i]) % M for i in range(ORDER)]


def product(series, M):
    out = [1] + [0] * (ORDER - 1)
    for s in series:
        out = series_mul(out, s, M)
    return out


def chain(count, p, d, zeros=True):
    """a random chain h_1 | ... | h_count with exactly d factors divisible by p"""
    out, h = [], 1
    for i in range(count):
        if h and i >= count - d:
            h *= p ** (random.choice([0, 0, 1, 2]) if i > count - d else random.choice([1, 1, 2]))
        h *= random.choice([1, 1, 1, 2, 11]) if h else 0
        if zeros and i >= count - d and random.random() < 0.12:
            h = 0
        out.append(h)
    return out


def check_formula_A():
    ok, count = True, 0
    for p in (3, 5):
        M = p ** CAP[p]
        for _ in range(60):
            n = random.randint(2, 4)
            word = [(random.randrange(n - 1), random.choice([-3, -2, -1, 1, 2, 3])) for _ in range(random.randint(1, 6))]
            P, _ = V.closed_braid([n] + [(1 if m > 0 else -1) * (i + 1) for i, m in word for _ in range(abs(m))])
            c = [a % M for a in V.expansion(P, ORDER)]
            s, good = braid_series(word, n, M), False
            for _ in range(2):
                t = c
                for _ in range(40):
                    good |= t == s or [-a % M for a in t] == s
                    t = times_t(t, M)
                s, c = c, s
            ok &= good
            count += 1
    V.report("Lemma A.1, formula (49): the series with the operators 1 - Phi_m Gamma_i agrees with the state sum", ok, "%d closed braids on 2 to 4 strands" % count)


def check_additional_factor(number):
    """Theorem 1.11(1)"""
    p, M, ok, tested, attained, stronger = 3, 3 ** CAP[3], True, 0, 0, 0
    links = 0
    while links < number:
        n = random.choice([5, 5, 7])
        word = []
        for _ in range(random.randint(n - 1, n + 3)):
            g = [(random.randrange(n - 1), random.choice([-1, 1])) for _ in range(random.randint(0, 2))]
            if random.random() < 0.25:
                i, e = random.randrange(n - 2), random.choice([1, -1])
                middle = [(i, e), (i + 1, e)] * 6
            else:
                middle = [(random.randrange(n - 1), random.choice([3, -3, 9, -9, 27]))]
            word += g + middle + [(i, -m) for i, m in reversed(g)]
        H = V.smith([row for row in [[int(r == c) - b for c, b in enumerate(line)][1:] for r, line in enumerate(V.burau(word[::-1], n))][1:]], n - 1)
        h = [1] * (n - 1 - len(H)) + H
        d = V.dimension(h, 3)
        if d < 4:
            continue
        links += 1
        c = braid_series(word, n, M)
        for j in range(1, d // 2 + 1):
            wanted = min(CAP[3], 1 + sum(v(a, 3) for a in h[:len(h) - 2 * j]))
            found = val(c[j], 3)
            ok &= found >= wanted
            if wanted < CAP[3]:
                tested += 1
                attained += found == wanted
                stronger += wanted > d - 2 * j + 1
    V.report("Theorem 1.11(1): 3 h_1...h_(r-2j) divides c_j", ok, "%d closed braids on 5 and 7 strands with d at least 4; %d pairs (link, j) with a finite bound, stronger than Theorem 1.7 in %d, attained in %d" % (links, tested, stronger, attained))


def ring_word(j):
    if j == 0:
        return []
    if j == 1:
        return [(0, 1), (1, 1)] * 6
    if j == 2:
        return [(0, 1), (1, 1), (2, 1), (3, 1)] * 10
    numbers = [int(a) for a in open(os.path.join(folder, "programs", "X2_ring9_%d.word" % j)).read().split()]
    return [(abs(a) - 1, 1 if a > 0 else -1) for a in numbers[2:]]


def attained_link(h, j, M):
    """the construction in the proof of Proposition A.8: the word of L_1, the exponents of the T(2, m_i) and the series"""
    q = len(h) - 2 * j
    word = ring_word(j)
    s = braid_series(word, 2 * j + 1, M)
    for i in range(2 * j):
        for m in ((h[q + i], -h[q + i]) if h[q + i] else ()):
            new = braid_series(word + [(i, m)], 2 * j + 1, M)
            if val(new[j], 3) == 1:
                word, s = word + [(i, m)], new
                break
        else:
            if h[q + i]:
                return None
    exponents = list(h[:q])
    for last in ([None] if q == 0 else [exponents[-1], -exponents[-1]]):
        if q:
            exponents[-1] = last
        total = product([s] + [two_strands(m, M) for m in exponents], M)
        wanted = min(CAP[3], 1 + sum(v(a, 3) for a in h[:q]))
        if val(total[j], 3) == wanted:
            return word, exponents, total
    return None


def group_of(word, n):
    H = V.closed_homology([(i, m) for i, m in word], n)
    return sorted((a for a in H if a != 1), key=lambda a: (a == 0, a))[:]


def check_attained(number):
    """Proposition A.8 and Corollary A.10"""
    M, ok, seen, both = 3 ** CAP[3], True, {}, 0
    for index in range(number):
        j = 3 if index % 40 == 39 else random.choice([1, 1, 2])
        d = 2 * j + random.randint(0, 2)
        r = d + random.randint(0, 1)
        h = chain(r, 3, d)
        if index % 5 == 0:
            h = [1] * (r - d) + [3 * random.choice([1, 1, 2])] * d
        link = attained_link(h, j, M)
        ok &= link is not None
        if link is None:
            continue
        word, exponents, total = link
        tail = [a for a in V.smith([[a if i == k else 0 for k in range(2 * j)] for i, a in enumerate(h[r - 2 * j:])], 2 * j) if a != 1]
        ok &= group_of(word, 2 * j + 1) == tail
        seen[j] = seen.get(j, 0) + 1
        if j == 1:
            for p in (5, 7):
                if V.dimension(h, p) >= 2:
                    N = p ** CAP[p]
                    s = product([braid_series(word, 3, N)] + [two_strands(m, N) for m in exponents], N)
                    ok &= val(s[1], p) == min(CAP[p], sum(v(a, p) for a in h[:r - 2]))
                    both += 1
    V.report("Proposition A.8: links with v_3(c_j) = 1 + v_3(h_1...h_(r-2j)); Corollary A.10", ok, "groups by j: %s; %d tests at p = 5, 7 for j = 1" % (dict(sorted(seen.items())), both))


def check_all_coefficients(number):
    """Theorem 1.11(2): the constructions in its proof; the least value found is compared with the theorem"""
    M, ok, pairs, seen = 3 ** CAP[3], True, 0, {}
    f = V.f
    for index in range(number):
        d = index % 8
        r = d + random.randint(0, 1)
        h = chain(r, 3, d) if index % 3 else [1] * (r - d) + [3] * d
        candidates = [product([two_strands(a, M) for a in h], M)]
        for i in range(1, d // 2 + 1):
            if d > 5 and i > 2 and index % 16 > 7 and i != d // 2:
                continue
            link = attained_link(h, i, M)
            ok &= link is not None
            if link:
                candidates.append(link[2])
            if d % 2 and 2 * i == d - 1:
                link = attained_link(h[:-1], i, M)
                ok &= link is not None
                if link:
                    candidates += [series_mul(link[2], two_strands(e * h[-1], M), M) for e in ((1, -1) if h[-1] else (1,))]
        least = [CAP[3]] * ORDER
        for s in candidates:
            for _ in range(5):
                least = [min(a, val(b, 3)) for a, b in zip(least, s)]
                s = times_t(s, M)
        for j in range(min(f(d) + 3, ORDER)):
            if j == 0:
                wanted = sum(v(a, 3) for a in h)
            elif 2 * j <= d:
                wanted = 1 + sum(v(a, 3) for a in h[:r - 2 * j])
            else:
                wanted = 1 if j < f(d) else 0
            skipped = d > 5 and index % 16 > 7 and 2 < j < d // 2
            ok &= skipped or least[j] == min(CAP[3], wanted)
            pairs += not skipped
        seen[d] = seen.get(d, 0) + 1
    V.report("Theorem 1.11(2): the least v_3(c_j) for a given group", ok, "%d pairs (group, j), groups by d: %s" % (pairs, seen))


def check_five(number):
    """Theorem 1.12 and Lemma A.9"""
    ok, first, second = True, 0, 0
    cache = {}
    for index in range(number):
        p = (5, 7)[index % 2]
        M = p ** CAP[p]
        d = random.randint(0, 6)
        r = d + random.randint(0, 2)
        h = chain(r, p, d)

        def F(a, b):
            if (a, b, p) not in cache:
                cache[a, b, p] = braid_series(ring_word(1) + ([(0, a)] if a else []) + ([(1, b)] if b else []), 3, M)
            return cache[a, b, p]
        for j in range(d // 2 + 1):
            q = r - 2 * j
            s = product([F(h[q + 2 * i], h[q + 2 * i + 1]) for i in range(j)] + [two_strands(a, M) for a in h[:q]], M)
            ok &= val(s[j], p) == min(CAP[p], sum(v(a, p) for a in h[:q]))
            first += 1
        g = d // 2
        s = product([F(h[r - 2 * i - 2], h[r - 2 * i - 1]) for i in range(g)] + [two_strands(a, M) for a in h[:r - 2 * g]], M)
        least = [CAP[p]] * ORDER
        for _ in range(ORDER):
            least = [min(a, val(b, p)) for a, b in zip(least, s)]
            s = times_t(s, M)
        ok &= not any(least[(d + 1) // 2 if d % 2 else max(d // 2, 0):])
        second += ORDER - (d + 1) // 2
    good = all(group_of(ring_word(1) + [(0, a), (1, b)], 3) == [c for c in V.smith([[a, 0], [0, b]], 2) if c != 1] for a, b in ((5, 25), (7, -14), (10, 15), (-5, 5)))
    V.report("Theorem 1.12 for p = 5, 7, and the group of F(m, m')", ok and good, "part (1): %d pairs (group, j); part (2): %d pairs" % (first, second))


def check_torus_links():
    """Proposition 6.4: closed braids, and formula (17)"""
    M, ok, count = 2 ** 29, True, 0
    for n, top in ((2, 6), (4, 5), (6, 3), (8, 1)):
        k = n // 2
        for m in range(1, top + 1):
            s = braid_series([(i, 1) for i in range(n - 1)] * (n * m), n, M)
            a = m ** k * factorial(n) // factorial(k)
            ok &= not any(s[:k - 1]) and s[k - 1] in (a % M, -a % M)
            count += 1
    pairs = 0
    for k in range(1, 13):
        for m in range(1, 7):
            total = {}                                                  # the right side of (17) in T = A^4, times T - 1
            for i in range(k + 1):
                b = comb(2 * k, k - i) - (comb(2 * k, k - i - 1) if i < k else 0)
                for e, sign in ((m * i * (i + 1) + i + 1, 1), (m * i * (i + 1) - i, -1)):
                    total[e] = total.get(e, 0) + sign * b
            low = min(total)
            c = [sum(b * comb(e - low, l) * (-1) ** (e - low - l) for e, b in total.items() if e - low >= l) for l in range(k + 1)]
            # (T - 1) Y in powers of x = 1 + T; T - 1 = -2 + ...
            ok &= not any(c[:k]) and abs(c[k]) == 2 * m ** k * factorial(2 * k) // factorial(k)
            pairs += 1
    V.report("Proposition 6.4: T(2k,2km) has order k-1 and |c_(k-1)| = m^k (2k)!/k!", ok, "%d closed braids on up to 8 strands; %d pairs (k, m) with formula (17)" % (count, pairs))


def check_every_power(number):
    """Proposition 7.3 for p^K: the construction in its proof, step by step"""
    ok, seen = True, {}
    for index in range(number):
        p, K, n = (2, 3, 5, 7)[index % 4], random.choice([2, 3, 4, 5]), random.choice([3, 5, 5, 7])
        size, q = n - 1, p ** (K + 1)
        form = lambda a, b: sum(a[i] * b[i + 1] - a[i + 1] * b[i] for i in range(size - 1))
        word = V.random_closed(n, p, random.randint(n - 2, n + 1))       # first letter first

        def matrix(word):                                               # b^0 on W modulo q, as a list of columns
            columns = [[int(a == b) for a in range(size)] for b in range(size)]
            for i, m in word:
                for y in columns:
                    w = [int(a == i) for a in range(size)]
                    y[i] = (y[i] - m * form(w, y)) % q
            return columns

        def difference(columns, y):                                     # (B - 1) y
            return [(sum(columns[c][r] * y[c] for c in range(size)) - y[r]) % q for r in range(size)]
        columns = matrix(word)
        start = [[a % p for a in c] for c in columns]
        C = [[(columns[c][r] - int(r == c)) % p for c in range(size)] for r in range(size)]
        lifts, free = V.null_space(C, p)
        d = len(lifts)
        mu = [[int(1 <= k - 1 <= b) - int(k + 1 <= b) for k in range(1, n)] for b in range(1, n)]
        dual = V.inverse(mu)
        for k in range(1, K):
            pk = p ** k
            image = [difference(columns, y) for y in lifts]
            chi = [[form(a, b) % (pk * p) for b in image] for a in lifts]
            ok &= all(a % pk == 0 for row in image for a in row) and all(chi[a][b] == chi[b][a] for a in range(d) for b in range(d))
            S = [[0] * size for _ in range(size)]
            for a in range(d):
                for b in range(d):
                    S[free[a]][free[b]] = -(chi[a][b] // pk)
            Q = [[sum(dual[i][a] * S[i][j] * dual[j][b] for i in range(size) for j in range(size)) for b in range(size)] for a in range(size)]
            weights = {(0, b + 1): sum(Q[a][b] for a in range(size)) for b in range(size)}
            weights.update({(a + 1, b + 1): -Q[a][b] for b in range(size) for a in range(b)})
            new = []
            for (a, b), m in weights.items():
                m = int(m) % p
                if m:
                    g = [(c - 1, -1) for c in range(b - 1, a, -1)]
                    new += [(i, -e) for i, e in reversed(g)] + [(b - 1, pk * m)] + g
            word = new + word                                           # the new braids act first
            columns = matrix(word)
            fresh = []
            for y in lifts:                                             # y - p^k z
                u = [a // pk for a in difference(columns, y)]
                ok &= all(a % pk == 0 for a in difference(columns, y))
                z = solve([[(columns[c][r] - int(r == c)) % p for c in range(size)] for r in range(size)], u, p)
                ok &= z is not None
                fresh.append([(a - pk * b) % q for a, b in zip(y, z or [0] * size)])
            lifts = fresh
        ok &= [[a % p for a in c] for c in columns] == start
        H = V.closed_homology([(i, m) for i, m in word], n)
        ok &= V.dimension(H, p) == d == V.dimension(H, p ** K)
        seen[d] = seen.get(d, 0) + 1
    V.report("Proposition 7.3 with p^K, p = 2, 3, 5, 7 and K = 2 to 5", ok, "%d closed braids on 3 to 7 strands, by d: %s" % (number, dict(sorted(seen.items()))))


def solve(A, b, p):
    """one solution of A z = b modulo p, or None"""
    size = len(b)
    A = [[a % p for a in row] + [c % p] for row, c in zip(A, b)]
    pivots, r = [], 0
    for c in range(size):
        i = next((i for i in range(r, size) if A[i][c]), None)
        if i is None:
            continue
        A[r], A[i] = A[i], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [a * inv % p for a in A[r]]
        for i in range(size):
            if i != r and A[i][c]:
                A[i] = [(a - A[i][c] * e) % p for a, e in zip(A[i], A[r])]
        pivots.append(c)
        r += 1
    if any(A[i][size] for i in range(r, size)):
        return None
    z = [0] * size
    for i, c in enumerate(pivots):
        z[c] = A[i][size]
    return z


def run(module):
    global V
    V = module
    check_formula_A()
    check_torus_links()
    check_every_power(400)
    check_additional_factor(400)
    check_attained(160)
    check_all_coefficients(64)
    check_five(300)
