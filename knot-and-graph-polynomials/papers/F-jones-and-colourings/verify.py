"""Checks the explicit numbers and the main statements of the paper on examples. Prints PASS or FAIL for each check.

Run: python3 verify.py [seed] [--long]     (a few minutes on two cores)
With --long the ring link with 718 crossings, which satisfies the condition of the proof modulo 9, is computed as well.

The checks in this file and in extra_checks.py need only the Python standard library. checks_theorem_P.py and checks_modulo_3.py also need numpy, and a few checks
in the last file need the Rust compiler rustc. What is missing is reported as SKIPPED. No proof depends on this program. In this file a link is given as the plat closure or the closure of a braid word: a list of
pairs (i, k), which means k half twists of the strands i and i+1 (counted from 0); negative k means the other direction.
The program computes the Jones polynomial with the state sum of the Kauffman bracket over planar matchings, and the
homology H of the double branched cover from the colouring relations of the diagram. The two computations share no code.
"""
import os
import random
import sys
import time
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

sys.dont_write_bytecode = True
import extra_checks
import checks_theorem_P
import checks_given_group
import checks_modulo_3

START = time.time()
LONG = "--long" in sys.argv
SEED = int(next((a for a in sys.argv[1:] if a != "--long"), 20261226))
random.seed(SEED)
RESULTS = []
INF = 10 ** 9


def report(label, ok, detail=""):
    word = "SKIPPED" if ok is None else ("PASS" if ok else "FAIL")
    RESULTS.append(word)
    print("%-7s %5.0f s  %s%s" % (word, time.time() - START, label, "  [%s]" % detail if detail else ""), flush=True)


# ---------------------------------------------------------------- Jones polynomial
def turn_back(match, i):
    """Apply the turn-back diagram e_i to a planar matching (a tuple of partners). Returns the new matching and whether a loop is split off."""
    a, b = match[i], match[i + 1]
    if a == i + 1:
        return match, True
    new = list(match)
    new[a], new[b] = b, a
    new[i], new[i + 1] = i + 1, i
    return tuple(new), False


def jones(cups, word, caps):
    """Coefficients of P in V = (unit) * P(t), lowest power first. cups and caps are planar matchings of the strands.

    A positive half twist is 1 + s e, a negative one is 1 + e/s, and a loop has the value -(s + 1/s). All terms are multiplied by
    powers of s so that only polynomials in s occur. A polynomial is stored as one integer, its value at s = 2^bits.
    The units left out for positive half twists do not depend on their number, so that two words that differ by positive half twists can be compared."""
    crossings = sum(abs(k) for _, k in word)
    bits = 2 * crossings + 2 * len(cups) + 20
    state = {cups: 1}
    for i, k in word:
        for _ in range(abs(k)):
            new = {}
            for match, value in state.items():
                keep = value if k > 0 else value << (2 * bits)
                new[match] = new.get(match, 0) + keep
                turned, loop = turn_back(match, i)
                add = -(value + (value << (2 * bits))) if loop else value << bits
                new[turned] = new.get(turned, 0) + add
            state = {m: v for m, v in new.items() if v}
    total = 0
    n = len(cups)
    for match, value in state.items():
        seen, loops = [False] * n, 0
        for a in range(n):
            if not seen[a]:
                loops += 1
                while not seen[a]:
                    seen[a] = True
                    b = match[a]
                    seen[b] = True
                    a = caps[b]
        # each loop is -(1+s^2)/s; multiply everything by s^(n/2)
        for _ in range(loops):
            value = -(value + (value << (2 * bits)))
        total += value << (bits * (n // 2 - loops))
    coeffs = []
    half, full = 1 << (bits - 1), 1 << bits
    while total:
        c = total & (full - 1)
        if c >= half:
            c -= full
        coeffs.append(c)
        total = (total - c) >> bits
    # divide by 1 + s^2 (one loop)
    quotient = []
    for q, c in enumerate(coeffs):
        quotient.append(c - (quotient[q - 2] if q >= 2 else 0))
    assert not any(quotient[-2:]), "not divisible by the value of a loop"
    first = next(q for q, c in enumerate(quotient) if c)
    assert not any(quotient[first + 1::2]), "mixed parity"
    return quotient[first % 2::2]          # P(t), possibly with zero coefficients at the start


def strip(P):
    P = list(P)
    while P and P[0] == 0:
        P.pop(0)
    while P and P[-1] == 0:
        P.pop()
    return P


def plat_ends(m):
    return tuple(a ^ 1 for a in range(2 * m))


def nested_ends(n):
    return tuple(2 * n - 1 - a for a in range(2 * n))


def plat(m, word):
    return jones(plat_ends(m), word, plat_ends(m))


def torus(n, q):
    """The closed braid (s_1 ... s_(n-1))^q, drawn on 2n strands."""
    return jones(nested_ends(n), [(i, 1) for _ in range(q) for i in range(n - 1)], nested_ends(n))


def torus_formula(n, twists):
    """T(n, n*twists) from the formula in the paper: (1+t)V up to a unit, then divided by 1+t."""
    terms = {}
    for q in range(n % 2, n + 1, 2):
        j = (n - q) // 2
        mult = comb(n, j) - (comb(n, j - 1) if j else 0)
        for r in range(q + 1):
            e = twists * q * (q + 2) + 2 * q - 4 * r
            terms[e] = terms.get(e, 0) + mult
    low = min(terms)
    a = [0] * ((max(terms) - low) // 4 + 1)
    for e, c in terms.items():
        a[(e - low) // 4] += c
    P = []
    for q, c in enumerate(a):
        P.append(c - (P[-1] if P else 0))
    assert P[-1] == 0
    return P[:-1]


def expansion(P, number):
    """c_0, ..., c_(number-1) with P(t) = sum c_j (t+1)^j."""
    return [sum(c * comb(k, j) * (-1) ** (k - j) for k, c in enumerate(P) if k >= j) for j in range(number)]


def multiply(P, Q):
    R = [0] * (len(P) + len(Q) - 1)
    for a, p in enumerate(P):
        for b, q in enumerate(Q):
            R[a + b] += p * q
    return R


# ---------------------------------------------------------------- homology of the double branched cover
def smith(matrix, columns):
    """Invariant factors of Z^columns / (rows), increasing by divisibility, 0 for an infinite cyclic summand."""
    M = [r[:] for r in matrix if any(r)]
    factors = []
    while M:
        while True:
            _, i, j = min((abs(v), i, j) for i, r in enumerate(M) for j, v in enumerate(r) if v)
            M[0], M[i] = M[i], M[0]
            for r in M:
                r[0], r[j] = r[j], r[0]
            pivot = M[0][0]
            for r in M[1:]:
                q = r[0] // pivot
                if q:
                    for c in range(len(r)):
                        r[c] -= q * M[0][c]
            for c in range(1, len(M[0])):
                q = M[0][c] // pivot
                if q:
                    for r in M:
                        r[c] -= q * r[0]
            if any(r[0] for r in M[1:]) or any(M[0][1:]):
                continue
            bad = next((r for r in M[1:] if any(v % pivot for v in r)), None)
            if bad is None:
                break
            M[0] = [a + b for a, b in zip(M[0], bad)]
        factors.append(abs(M[0][0]))
        M = [r[1:] for r in M[1:]]
        M = [r for r in M if any(r)]
    return factors + [0] * (columns - len(factors))


def homology(cups, word, caps):
    """All invariant factors of H (including 1), from the colouring relations; the group of colourings is Hom(H + Z, B)."""
    n = len(cups)
    arcs = [a for a in range(n) if a < cups[a]]
    colour = [None] * n
    for v, a in enumerate(arcs):
        unit = [int(w == v) for w in range(len(arcs))]
        colour[a] = colour[cups[a]] = unit
    for i, k in word:                      # k half twists add k(a-b) to both colours (a, b)
        a, b = colour[i], colour[i + 1]
        diff = [p - q for p, q in zip(a, b)]
        a, b = [p + k * q for p, q in zip(a, diff)], [p + k * q for p, q in zip(b, diff)]
        colour[i], colour[i + 1] = a, b
    # an odd number of half twists also exchanges the strands: (a,b) -> (2a-b, a) is a + (a-b), b + (a-b)
    rows = [[p - q for p, q in zip(colour[a], colour[caps[a]])] for a in range(n) if a < caps[a]]
    factors = smith(rows, len(arcs))
    assert factors[-1] == 0
    return factors[:-1]


def plat_homology(m, word):
    return homology(plat_ends(m), word, plat_ends(m))


def bound(factors, j):
    """The product of all invariant factors except the 2j largest."""
    product = 1
    for h in factors[:max(0, len(factors) - 2 * j)]:
        product *= h
    return product


def divides(b, c):
    return c == 0 if b == 0 else c % b == 0


def valuation(c, p):
    if c == 0:
        return INF
    v = 0
    while c % p == 0:
        c //= p
        v += 1
    return v


def dimension(factors, p):
    return sum(h % p == 0 for h in factors)


def f(d):
    return min(d, (d + 1) // 2 + 2)


def level3(P):
    return min(j + 2 * valuation(c, 3) for j, c in enumerate(expansion(P, len(P))))


# ---------------------------------------------------------------- the operators Gamma_i on the exterior algebra
def add(a, b, factor=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + factor * v
    return {k: v for k, v in r.items() if v}


def sign(mask, i):
    return -1 if bin(mask & ((1 << i) - 1)).count("1") % 2 else 1


def create(i, a):
    return {m | 1 << i: sign(m, i) * v for m, v in a.items() if not m >> i & 1}


def contract(i, a):
    return {m ^ 1 << i: sign(m, i) * v for m, v in a.items() if m >> i & 1}


def scale(a, c):
    return {m: c * v for m, v in a.items() if c * v}


def phi(i, a, t):
    return add(contract(i + 1, a), contract(i, a), t)


def h(i, a, t):
    g = phi(i, a, t)
    both = {m: v for m, v in a.items() if m >> i & 3 == 3}
    return add(add(create(i, g), create(i + 1, g)), both, -(1 + t))


def check_relations():
    # The entries of the products have degree at most 3 in t, so five values of t decide the identities.
    ok, cases = True, 0
    for t in (1, 2, 3, 5, -4):
        for n in range(2, 7):
            for mask in range(1 << n):
                a = {mask: 1}
                for i in range(n - 1):
                    hi = h(i, a, t)
                    ok &= h(i, hi, t) == scale(hi, 1 + t)
                    for j in range(n - 1):
                        if abs(i - j) == 1:
                            ok &= h(i, h(j, hi, t), t) == scale(hi, t)
                        elif i != j:
                            ok &= h(j, hi, t) == h(i, h(j, a, t), t)
                        cases += 1
    report("Lemma 3.1: the three relations of the operators Gamma_i, for 2 to 6 strands", ok, "%d cases" % cases)


def random_word(m, p, blocks):
    """Random products that contain conjugates of p-th powers, so that d_p is often large."""
    word = []
    for _ in range(blocks):
        g = [(random.randrange(2 * m - 1), random.choice([-1, 1])) for _ in range(random.randint(0, 3))]
        middle = [(random.randrange(2 * m - 1), random.choice([p, -p, p, 2 * p if p < 5 else p]))]
        word += g + middle + [(i, -k) for i, k in reversed(g)]
    word += [(random.randrange(2 * m - 1), random.choice([-1, 1])) for _ in range(random.randint(0, 4))]
    return word


# ---------------------------------------------------------------- the checks of the paper
def check_named():
    P44, P36 = strip(torus(4, 4)), strip(torus(3, 6))
    ok = P44 in ([2, 1, 2, 1, 0, 1, 0, 1], [-2, -1, -2, -1, 0, -1, 0, -1], [1, 0, 1, 0, 1, 2, 1, 2], [-1, 0, -1, 0, -1, -2, -1, -2])
    report("T(4,4): V = unit * (2+t+2t^2+t^3+t^5+t^7), up to mirror image, by the state sum", ok, str(P44))
    c = expansion([2, 1, 2, 1, 0, 1, 0, 1], 6)
    report("T(4,4): expansion 12x-32x^2+46x^3-40x^4+22x^5+..., and c_1 = +-12 for both programs",
           c == [0, 12, -32, 46, -40, 22] and abs(expansion(P44, 2)[1]) == 12 and strip(torus_formula(4, 1)) == [2, 1, 2, 1, 0, 1, 0, 1], str(c))
    ok = [abs(a) for a in P36] in ([2, 0, 0, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 0, 2]) and strip(torus_formula(3, 2)) == [2, 0, 0, 0, 0, 1, 0, 1]
    report("T(3,6): V = unit * (2+t^5+t^7), up to mirror image, c_0 = 0 and c_1 = +-12", ok and abs(expansion(P36, 2)[1]) == 12 and expansion(P36, 1) == [0])
    ends = nested_ends(3)
    report("T(3,6): H = Z^2", [a for a in homology(ends, [(i, 1) for _ in range(6) for i in range(2)], ends) if a != 1] == [0, 0])


def check_even_torus_links():
    ok, seen = True, []
    for k in range(1, 6):
        n = 2 * k
        P = torus(n, n)
        c = expansion(P, k + 1)
        ends = nested_ends(n)
        H = [a for a in homology(ends, [(i, 1) for _ in range(n) for i in range(n - 1)], ends) if a != 1]
        ok &= not any(c[:k - 1]) and abs(c[k - 1]) == factorial(2 * k) // factorial(k) and H == [2] + [0] * (2 * k - 2)
        seen.append(abs(c[k - 1]))
    report("T(2k,2k), k = 1..5, by the state sum: order k-1 at t = -1, leading coefficient (2k)!/k!, H = Z^(2k-2) + Z/2", ok, str(seen))
    ok = True
    for k in range(1, 17):
        c = expansion(torus_formula(2 * k, 1), k)
        ok &= not any(c[:k - 1]) and abs(c[k - 1]) == factorial(2 * k) // factorial(k)
    report("T(2k,2k), k = 1..16, by the formula for torus links: the same order and leading coefficient", ok)
    P = torus(8, 8)
    c = expansion(strip(torus_formula(8, 1)), 5)
    ends = nested_ends(8)
    H = homology(ends, [(i, 1) for _ in range(8) for i in range(7)], ends)
    ok = level3(P) == 5 and dimension(H, 3) == 6 and abs(c[3]) == 1680 and level3(multiply(P, [1, 1])) == 6
    report("T(8,8): d_3 = 6 and level 5; with a split circle d_3 = 7 and level 6; as in Remark 8.4", ok and f(6) == 5 and f(7) == 6)
    report("Values of f(d) for d = 0..11", [f(d) for d in range(12)] == [0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8])


def check_sharpness():
    ok = True
    T44 = torus_formula(4, 1)
    for p in (5, 7):
        T2p = strip(jones(plat_ends(2), [(1, p)], plat_ends(2)))
        ok &= abs(expansion(T2p, 1)[0]) == p
        for j in range(4):
            for e in range(4):
                P = [1]
                for _ in range(j):
                    P = multiply(P, T44)
                for _ in range(e):
                    P = multiply(P, T2p)
                c = expansion(P, j + 1)
                ok &= not any(c[:j]) and abs(c[j]) == 12 ** j * p ** e
    report("Proposition 1.3: connected sums of j copies of T(4,4) and d-2j copies of T(2,p): c_j = +-12^j p^(d-2j), p = 5, 7, j <= 3, d-2j <= 3", ok)


def check_theorem_A(number):
    ok_a = ok_b = ok_det = ok_f = ok_x = ok_two = ok_lm = True
    count, large, infinite, nontrivial = {}, 0, 0, 0
    for index in range(number):
        p = (2, 3, 5, 7)[index % 4]
        m = random.choice([2, 3, 3, 4, 4, 5])
        word = random_word(m, p, random.randint(m - 1, 2 * m if p < 5 else m + 1))
        P = plat(m, word)
        H = plat_homology(m, word)
        c = expansion(P, max(m + 1, len(P)))
        ok_det &= abs(c[0]) == bound(H, 0)
        for j, a in enumerate(c):
            b = bound(H, j)
            ok_a &= divides(b, a)
            nontrivial += j > 0 and b != 1
            for q in (2, 3, 5, 7):
                ok_b &= valuation(a, q) >= dimension(H, q) - 2 * j
        d3 = dimension(H, 3)
        ok_lm &= norm_at_sixth_root(P) == 3 ** d3
        ok_f &= min(j + 2 * valuation(a, 3) for j, a in enumerate(c)) >= f(d3)
        ok_x &= all(valuation(a, 3) >= e3(d3, j) for j, a in enumerate(c))
        ok_two &= all(valuation(a, 2) >= dimension(H, 2) - j for j, a in enumerate(c))
        d = dimension(H, p)
        count[d] = count.get(d, 0) + 1
        infinite += 0 in H
    detail = "%d plats with 2 to 5 bridges, %d with infinite H, links by d_p: %s" % (number, infinite, dict(sorted(count.items())))
    report("|c_0| is the order of H (0 if H is infinite)", ok_det, detail)
    report("Theorem 1.1 on the same links", ok_a, "%d pairs (link, j) with j > 0 and a bound different from 1" % nontrivial)
    report("Corollary 1.2 on the same links for p = 2, 3, 5, 7", ok_b)
    report("Theorem 1.6 on the same links", ok_f)
    report("Proposition 9.1 on the same links: |V|^2 = 3^d at t = e^(i pi/3)", ok_lm)
    report("The lower bounds of Theorem 1.7 (Proposition 8.3) on the same links", ok_x)
    report("Remark 13.4 on the same links: 2^(d-j) divides c_j, d = d_2", ok_two)


def check_moves(number):
    """Theorem 1.4 in its integral form: V' - V is Phi times an element of I_(d-1)."""
    ok, count = True, {}
    for index in range(number):
        p = (3, 5, 7)[index % 3]
        m = random.choice([2, 3, 3, 4])
        word = random_word(m, p, random.randint(1, m))
        place, i = random.randint(0, len(word)), random.randrange(2 * m - 1)
        moved = word[:place] + [(i, p)] + word[place:]
        H, H2 = plat_homology(m, word), plat_homology(m, moved)
        d = dimension(H, p)
        ok &= dimension(H2, p) == d
        P, P2 = plat(m, word), plat(m, moved)
        # In the normalisation of jones() the p-move does not change the unit; the two lists start at the same power of s or the parity differs.
        size = max(len(P), len(P2))
        D = [(P2[k] if k < len(P2) else 0) - (P[k] if k < len(P) else 0) for k in range(size)]
        Phi = [(-1) ** k for k in range(p)]
        Q = []
        for k in range(size):               # division by Phi, lowest power first
            Q.append(D[k] - sum(Phi[r] * Q[k - r] for r in range(1, min(p, k + 1))))
        ok &= not any(Q[max(0, size - p + 1):])
        for j, a in enumerate(expansion(Q, size)):
            ok &= valuation(a, p) >= max(d - 1, 0) - 2 * j
        count[(p, d)] = count.get((p, d), 0) + 1
    report("Theorem 1.4: V' - uV lies in Phi * I_max(d-1,0), and d does not change, for p = 3, 5, 7", ok, "%d pairs; (p, d): %s" % (number, dict(sorted(count.items()))))


def random_closed(n, p, blocks):
    """A random closed braid on n strands, built from conjugates of p-th powers and a few single letters; first letter first."""
    word = []
    for _ in range(blocks):
        g = [(random.randrange(n - 1), random.choice([-1, 1])) for _ in range(random.randint(0, 2))]
        word += g + [(random.randrange(n - 1), random.choice([p, -p]))] + [(i, -k) for i, k in reversed(g)]
    return word + [(random.randrange(n - 1), random.choice([-1, 1])) for _ in range(random.randint(0, 3))]


def burau(word, n):
    """The matrix B = b^0(beta), as a list of rows."""
    images = []
    for c in range(n):
        y = [int(a == c) for a in range(n)]
        for i, k in word:
            diff = y[i] - y[i + 1]
            y[i] += k * diff
            y[i + 1] += k * diff
        images.append(y)
    return [[images[c][r] for c in range(n)] for r in range(n)]


def closed_homology(word, n):
    ends = nested_ends(n)
    return homology(ends, word, ends)


def check_action(number):
    """Lemma 4.2(a): the matrix N = 1 - B without its first row and column presents H."""
    ok, infinite = True, 0
    for index in range(number):
        n = random.randint(2, 7)
        word = random_closed(n, (2, 3, 5)[index % 3], random.randint(0, n))
        B = burau(word, n)
        N = [[int(r == c) - B[r][c] for c in range(1, n)] for r in range(1, n)]
        H = closed_homology(word, n)
        ok &= smith(N, n - 1) == [h for h in H if h != 1][-(n - 1):] or smith(N, n - 1) == [1] * (n - 1 - len([h for h in H if h != 1])) + [h for h in H if h != 1]
        infinite += 0 in H
    report("Lemma 4.2(a): the cokernel of N is H", ok, "%d closed braids on 2 to 7 strands, %d with infinite H" % (number, infinite))


def induced(columns, a):
    """Lambda(c) for a linear map c with the given columns."""
    result = {}
    for mask, value in a.items():
        product = {0: value}
        for i in reversed(range(len(columns))):
            if mask >> i & 1:
                new = {}
                for k, entry in enumerate(columns[i]):
                    if entry:
                        new = add(new, create(k, product), entry)
                product = new
        result = add(result, product)
    return result


def check_small_rank():
    """The formula in the proof of Lemma 3.3: S_i^(+-1) as a combination of three operators Lambda(b eps_Z) and Lambda(b)."""
    ok, n = True, 4
    for t in (Fraction(2), Fraction(3), Fraction(-5, 2), Fraction(7), Fraction(1, 3)):
        x = 1 + t
        for i in range(n - 1):
            for positive in (True, False):
                factor, g = (Fraction(1), 1 / t) if positive else (1 / t, Fraction(1))
                columns = []
                for c in range(n):                          # b(f) = f - factor * phi_i(f) w_i with phi_i = t e_i^* + e_(i+1)^*
                    y = [Fraction(int(a == c)) for a in range(n)]
                    value = factor * (t if c == i else 1 if c == i + 1 else 0)
                    y[i] -= value
                    y[i + 1] -= value
                    columns.append(y)
                for mask in range(1 << n):
                    left = add({mask: Fraction(1)}, h(i, {mask: Fraction(1)}, t), -factor)
                    weight = (1 - x * g) + x * g * ((not mask >> i & 1) + (not mask >> i + 1 & 1) - (not mask >> i & 3))
                    ok &= left == induced(columns, scale({mask: Fraction(1)}, weight))
    report("Lemma 3.3: the formula for S_i and its inverse by maps of small rank, 4 strands, five values of t", ok)


def check_squares():
    """Lemma 7.4: the vectors v_(a,b) come from the w_b by braids, and their squares span all integral symmetric forms."""
    ok = True
    for n in range(3, 12, 2):
        size = n - 1
        rows = []
        for a in range(size):
            for b in range(a + 1, size + 1):
                y = [int(k in (b - 1, b)) for k in range(n)]                # w_b, counted from 1
                for c in range(b - 1, a, -1):                               # the inverse of b^0_c for c = b-1, ..., a+1
                    diff = y[c - 1] - y[c]
                    y[c - 1] -= diff
                    y[c] -= diff
                v = [0] * n
                for c in range(a, b):
                    v[c] += 1
                    v[c + 1] += 1
                ok &= y == v
                form = []                                                   # <v, w_k>, with v = w_(a+1) + ... + w_b
                for k in range(1, n):
                    form.append(int(a + 1 <= k - 1 <= b) - int(a + 1 <= k + 1 <= b))
                rows.append([form[i] * form[j] for i in range(size) for j in range(i, size)])
        ok &= all(f == 1 for f in smith(rows, size * (size + 1) // 2))
    report("Lemma 7.4: v_(a,b) = b^0(g) w_b, and the squares span all integral symmetric forms, n = 3, 5, ..., 11", ok)


def null_space(M, p):
    """A basis of the kernel modulo p, and the free columns; the basis is the identity matrix on the free columns."""
    M, size, pivots, r = [[a % p for a in row] for row in M], len(M[0]), [], 0
    for c in range(size):
        i = next((i for i in range(r, len(M)) if M[i][c]), None)
        if i is None:
            continue
        M[r], M[i] = M[i], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [a * inv % p for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                M[i] = [(a - M[i][c] * b) % p for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(size) if c not in pivots]
    basis = []
    for c in free:
        v = [0] * size
        v[c] = 1
        for i, q in enumerate(pivots):
            v[q] = -M[i][c] % p
        basis.append(v)
    return basis, free


def check_raising(number):
    """Proposition 7.3: the construction in its proof, carried out for random closed braids."""
    ok, changed, seen = True, 0, {}
    for index in range(number):
        p, n = (3, 5, 7)[index % 3], random.choice([3, 5, 5, 7])
        size = n - 1
        word = random_closed(n, p, random.randint(n - 2, n + 1))
        columns = []                                                        # B on W in the basis w_1, ..., w_(n-1)
        for k in range(size):
            y = [int(a in (k, k + 1)) for a in range(n)]
            for i, m in word:
                diff = y[i] - y[i + 1]
                y[i] += m * diff
                y[i + 1] += m * diff
            coordinates = []
            for a in range(size):
                coordinates.append(y[a] - (coordinates[-1] if coordinates else 0))
            columns.append(coordinates)
        C = [[columns[c][r] - int(r == c) for c in range(size)] for r in range(size)]
        K, free = null_space(C, p)
        d = len(K)
        form = lambda u, v: sum(u[i] * v[i + 1] - u[i + 1] * v[i] for i in range(size - 1))
        image = [[sum(C[r][c] * k[c] for c in range(size)) for r in range(size)] for k in K]
        chi = [[form(u, v) % p ** 2 for v in image] for u in K]
        ok &= all(a % p == 0 for row in chi for a in row) and all(chi[a][b] == chi[b][a] for a in range(d) for b in range(d))
        # The symmetric form S = -chi/p on the free coordinates, written with mu_b = <v_(0,b), . >
        S = [[0] * size for _ in range(size)]
        for a in range(d):
            for b in range(d):
                S[free[a]][free[b]] = -(chi[a][b] // p)
        # The basis dual to mu_1, ..., mu_(n-1): solve mu_b(z_a) = delta over the integers by <v_(0,b), w_k> = [k-1 <= b] - [k+1 <= b] for k > 1.
        mu = [[int(1 <= k - 1 <= b) - int(k + 1 <= b) for k in range(1, n)] for b in range(1, n)]
        dual = inverse(mu)
        Q = [[sum(dual[i][a] * S[i][j] * dual[j][b] for i in range(size) for j in range(size)) for b in range(size)] for a in range(size)]
        weights = {}
        for b in range(size):
            weights[0, b + 1] = sum(Q[a][b] for a in range(size))
            for a in range(b):
                weights[a + 1, b + 1] = -Q[a][b]
        start = []
        for (a, b), m in weights.items():
            m = int(m) % p
            m -= p if 2 * m > p else 0
            if m:
                g = [(c - 1, -1) for c in range(b - 1, a, -1)]              # first letter first
                start += [(i, -k) for i, k in reversed(g)] + [(b - 1, p * m)] + g
        before, after = closed_homology(word, n), closed_homology(start + word, n)
        ok &= dimension(before, p) == d == dimension(after, p) == dimension(after, p * p)
        changed += dimension(before, p * p) < d
        seen[d] = seen.get(d, 0) + 1
    report("Proposition 7.3: the construction makes all d invariant factors divisible by p^2, p = 3, 5, 7", ok,
           "%d closed braids on 3 to 7 strands, %d had a factor divisible by p only; by d: %s" % (number, changed, dict(sorted(seen.items()))))


def inverse(M):
    size = len(M)
    A = [[Fraction(a) for a in row] + [Fraction(int(i == j)) for j in range(size)] for i, row in enumerate(M)]
    for c in range(size):
        i = next(i for i in range(c, size) if A[i][c])
        A[c], A[i] = A[i], A[c]
        A[c] = [a / A[c][c] for a in A[c]]
        for i in range(size):
            if i != c and A[i][c]:
                A[i] = [a - A[i][c] * b for a, b in zip(A[i], A[c])]
    return [row[size:] for row in A]


def norm_at_sixth_root(P):
    """|P(e^(i pi/3))|^2 as an exact integer; z = e^(i pi/3) satisfies z^2 = z - 1."""
    a, b, u, v = 0, 0, 1, 0                                                 # u + v z runs through the powers of z
    for c in P:
        a, b = a + c * u, b + c * v
        u, v = -v, u + v
    return a * a + a * b + b * b


def check_heisenberg(number):
    """Lemma 9.2: the algebra with the basis U_v, for t = e^(i pi/3)."""
    zeta, omega = complex(0.5, 3 ** 0.5 / 2), complex(-0.5, 3 ** 0.5 / 2)
    xi = 1 + zeta
    pair = lambda u, v: sum(u[i] * v[i + 1] - u[i + 1] * v[i] for i in range(len(u) - 1))

    def product(a, b):
        r = {}
        for u, c in a.items():
            for v, e in b.items():
                w = tuple((x + y) % 3 for x, y in zip(u, v))
                r[w] = r.get(w, 0) + c * e * omega ** (-pair(u, v) % 3)
        return r

    def letter(i, size, positive):                                          # 1 - eta_i, or its adjoint, which is the inverse
        unit = lambda k: tuple(k % 3 if a == i else 0 for a in range(size))
        c, e = 1 - xi / 3, -xi / 3
        if not positive:
            c, e = c.conjugate(), e.conjugate()
        return {unit(0): c, unit(1): e, unit(2): e}

    ok = True
    for size in (1, 2, 3, 4):
        for i in range(size):
            for index in range(3 ** size):
                v = tuple(index // 3 ** a % 3 for a in range(size))
                w_i = tuple(int(a == i) for a in range(size))
                image = tuple((a - pair(w_i, v) * b) % 3 for a, b in zip(v, w_i))
                result = product(product(letter(i, size, True), {v: 1}), letter(i, size, False))
                ok &= all(abs(c - (u == image)) < 1e-9 for u, c in result.items()) and image in result
    report("Lemma 9.2(c): 1 - eta_i is unitary and maps U_v to U_v', for all v, 2 to 5 strands", ok)
    ok, seen = True, {}
    for _ in range(number):
        n = random.randint(2, 5)
        word = random_closed(n, 3, random.randint(0, n))
        g = {(0,) * (n - 1): 1}
        for i, k in word:                                                   # products act from right to left
            for _ in range(abs(k)):
                g = product(letter(i, n - 1, k > 0), g)
        d = dimension(closed_homology(word, n), 3)
        ok &= abs(3 ** (n - 1) * abs(g.get((0,) * (n - 1), 0)) ** 2 - 3 ** d) < 1e-6
        ends = nested_ends(n)
        ok &= norm_at_sixth_root(jones(ends, word, ends)) == 3 ** d
        seen[d] = seen.get(d, 0) + 1
    report("Lemma 9.2(b): |V|^2 = 3^(n-1) |coefficient of U_0|^2 = 3^d", ok, "%d closed braids; by d: %s" % (number, dict(sorted(seen.items()))))


# ---------------------------------------------------------------- the exact statement for p = 3
def e3(d, j):
    """The lower bound for v_3(c_j), and the exact minimum in Theorem 1.7."""
    if j == 0:
        return d
    return max(d - 2 * j + 1, 1) if j < f(d) else 0


def check_lower_bound_numbers():
    ok = True
    for d in range(1, 41):
        for j in range(0, 61):
            terms = [1 + e3(d - 1, j)]                      # 3 c_j - 3 c_(j-1) + c_(j-2)
            terms += [1 + e3(d - 1, j - 1)] if j >= 1 else []
            terms += [e3(d - 1, j - 2)] if j >= 2 else []
            ok &= min(terms) >= e3(d, j) and e3(d, j) >= e3(d, j + 1) and e3(d, j) >= e3(d - 1, j)
            ok &= 2 * e3(d, j) + j >= f(d) and (j == 0 or e3(d, j) >= d - 2 * j + 1)
    report("Lemma 8.1: the inequalities between the numbers e(d,j), for d <= 40 and j <= 60", ok)


def closed_braid(letters):
    """V and H for a closed braid given by letters +-1, ..., +-(n-1)."""
    n, word = letters[0], [(abs(g) - 1, 1 if g > 0 else -1) for g in letters[1:]]
    ends = nested_ends(n)
    return jones(ends, word, ends), homology(ends, word, ends)


def check_first_links():
    ok, seen = True, []
    for n, first in ((3, 12), (5, 240)):
        P, H = closed_braid([n] + list(range(1, n)) * (2 * n))
        j = (n - 1) // 2
        for c in (expansion(P, j + 1), expansion(torus_formula(n, 2), j + 1)):
            ok &= not any(c[:j]) and abs(c[j]) == first and valuation(c[j], 3) == 1
            seen.append(abs(c[j]))
        ok &= [a for a in H if a != 1] == [0] * (2 * j)
    report("T(3,6) and T(5,10): c_1 = +-12 and c_2 = +-240, earlier coefficients 0, H = Z^2 and Z^4, by the state sum and by the formula", ok, str(seen))


def wedge(a, b):
    """Product in an exterior algebra; a basis element is a bit mask, in increasing order."""
    r = {}
    for m, u in a.items():
        for k, v in b.items():
            if not m & k:
                swaps = sum(bin(k & ((1 << i) - 1)).count("1") for i in range(m.bit_length()) if m >> i & 1)
                r[m | k] = r.get(m | k, 0) + (-1) ** swaps * u * v
    return {m: v for m, v in r.items() if v}


def check_block():
    """The symbol of S_c for c = (s_1 s_2 s_3 s_4)^10. In Lambda(M + M*) the bits 0..4 are e_1..e_5 and the bits 5..9 are the dual basis."""
    n = 5

    def times_t(a):                                         # t = x - 1, modulo x^3; the key is (power of x, mask)
        return add({(q + 1, m): v for (q, m), v in a.items() if q < 2}, a, -1)

    columns = []
    for start in range(1 << n):
        a = {(0, start): 1}
        for _ in range(10):
            for i in reversed(range(n - 1)):                # products act from right to left
                g = {(q, m): v for (q, m), v in a.items() if m >> i & 3 == 1}      # contains e_i only
                g = add(times_t(g), {(q, m ^ 3 << i): v for (q, m), v in a.items() if m >> i & 3 == 2})
                a = add(a, add(g, {(q, m ^ 3 << i): v for (q, m), v in g.items()}), -1)
        columns.append(a)
    ok = all((0, s, m) == (0, s, s) and v == 1 for s, a in enumerate(columns) for (q, m), v in a.items() if q == 0)
    parts = [{} for _ in range(3)]                           # coefficients of e_P iota_Q, for x^0, x^1, x^2
    for Q in sorted(range(1 << n), key=lambda m: bin(m).count("1")):
        rest = dict(columns[Q])
        for q in range(3):
            for (P, small), v in parts[q].items():
                if small & ~Q == 0:
                    b = {Q: 1}
                    for i in range(n):
                        if small >> i & 1:
                            b = contract(i, b)
                    for m, u in wedge({P: 1}, b).items():
                        rest[q, m] = rest.get((q, m), 0) - u * v
        for (q, P), v in rest.items():
            if v:
                parts[q][P, Q] = v
    ok &= all(bin(Q).count("1") <= 2 * q for q in range(3) for _, Q in parts[q])

    def symbol(q):
        r = {}
        for (P, Q), v in parts[q].items():
            size = bin(Q).count("1")
            if size == 2 * q:                               # iota_Q contains the contractions in decreasing order
                r[P | Q << n] = v * (-1) ** (size * (size - 1) // 2)
        return r

    def vector(*coefficients):
        return {1 << i: v for i, v in enumerate(coefficients) if v}

    def dual(sign_, *vectors):                              # the form sign * <w_i + w_k + ..., . > for a list of indices i
        r = {}
        for i in vectors:
            r = add(r, {1 << (n + i + 1): 1, 1 << (n + i): -1}, sign_)
        return r

    a1, b1, a2, b2 = vector(1, 1), vector(0, 1, 1), vector(1, 1, 1, 1), vector(0, 0, 0, 1, 1)       # w_1, w_2, w_1+w_3, w_4
    a1s, b1s, a2s, b2s = dual(-1, 1), dual(1, 0), dual(-1, 3), dual(1, 0, 2)
    hh = add(add(wedge(a1, a1s), wedge(b1, b1s)), add(wedge(a2, a2s), wedge(b2, b2s)))
    ee = add(wedge(a1, b1), wedge(a2, b2))
    ff = add(wedge(b1s, a1s), wedge(b2s, a2s))
    theta = add(scale(wedge(hh, hh), 2), wedge(ee, ff), 8)
    square = wedge(theta, theta)
    ok &= symbol(1) == theta and scale(symbol(2), 2) == square and not wedge(square, theta)
    report("Lemma 12.1: S_c = 1 at x = 0, at most 2k pairs at x^k, symbol 1 + x Theta + x^2 Theta^2/2, Theta^3 = 0", ok, "%d and %d coefficients" % (len(symbol(1)), len(symbol(2))))


def ring_formula(j):
    pairs = [j * comb(j - i, i) // (j - i) for i in range(j // 2 + 1)]                  # sets of i disjoint edges of a cycle
    value = Fraction(3) + sum(Fraction(m * 3 ** (j - i), 2 ** i) for i, m in enumerate(pairs))
    return 8 ** j * value


def check_ring_formula():
    """Expands exp(24 sum T_k + 4 sum B_(k,k+1)) in the algebra with the basis 1, h, e, f, T for each plane."""
    product = {(0, 0): (0, 1), (1, 1): (4, 2), (2, 3): (4, 1), (3, 2): (4, 1)}
    for i in range(1, 5):
        product[0, i] = product[i, 0] = (i, 1)

    def mul(a, b):
        r = {}
        for p, u in a.items():
            for q, v in b.items():
                w, key = u * v, []
                for i, k in zip(p, q):
                    if (i, k) not in product:
                        break
                    key.append(product[i, k][0])
                    w *= product[i, k][1]
                else:
                    r[tuple(key)] = r.get(tuple(key), 0) + w
        return r

    ok, seen = True, []
    for j in range(3, 9):
        def unit(**places):
            return tuple(places.get("p%d" % i, 0) for i in range(j))
        total = {unit(): Fraction(1)}
        for k in range(j):
            a, b = "p%d" % k, "p%d" % ((k + 1) % j)
            theta = {unit(**{a: 4}): 12, unit(**{b: 4}): 12, unit(**{a: 1, b: 1}): 4, unit(**{a: 2, b: 3}): 8, unit(**{a: 3, b: 2}): 8}
            block = add(add({unit(): 1}, theta), mul(theta, theta), Fraction(1, 2))
            total = mul(total, block)
        value = total[(4,) * j]
        ok &= value == ring_formula(j) and value % 9 in (3, 6)
        seen.append(int(value))
    report("Equation (35): the top coefficient q_j of the ring for j = 3..8, by a direct expansion; divisible by 3 and not by 9", ok, str(seen))


def check_ring_link(name, j):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "programs", name)
    numbers = [int(a) for a in open(path).read().split()]
    P, H = closed_braid([numbers[0]] + numbers[2:])
    c = expansion(P, j + 4)
    ok = numbers[1] == len(numbers) - 2 and [a for a in H if a != 1] == [0] * (2 * j) and not any(c[:j]) and valuation(c[j], 3) == 1
    ok &= min(i + 2 * valuation(a, 3) for i, a in enumerate(c)) == f(2 * j)
    exact = name.startswith("X2")                            # these braids satisfy the condition modulo 9
    ok &= not exact or c[j] % 9 in (3 * 8 ** j % 9, -3 * 8 ** j % 9)
    report("Ring link M_%d, %d strands, %d crossings (%s): H = Z^%d, c_0..c_%d = 0, v_3(c_%d) = 1, level %d" % (j, numbers[0], numbers[1], name, 2 * j, j - 1, j, f(2 * j)), ok, "c_%d = %d" % (j, c[j]) if abs(c[j]) < 10 ** 30 else "c_%d has %d digits" % (j, len(str(abs(c[j])))))


if __name__ == "__main__":
    check_relations()
    check_small_rank()
    check_action(1500)
    check_named()
    check_even_torus_links()
    check_sharpness()
    check_theorem_A(6000)
    check_moves(3000)
    check_squares()
    check_raising(900)
    check_heisenberg(150)
    check_lower_bound_numbers()
    check_first_links()
    check_block()
    check_ring_formula()
    check_ring_link("X1_ring_3.word", 3)
    extra_checks.run(sys.modules[__name__])
    if LONG:
        check_ring_link("X2_ring9_3.word", 3)
    checks_theorem_P.run(sys.modules[__name__], extra_checks)
    checks_given_group.run(sys.modules[__name__])
    checks_modulo_3.run_all(sys.modules[__name__])
    print("%d PASS, %d FAIL, %d SKIPPED, %.0f seconds, seed %d" % (RESULTS.count("PASS"), RESULTS.count("FAIL"), RESULTS.count("SKIPPED"), time.time() - START, SEED))
    sys.exit(1 if "FAIL" in RESULTS else 0)
