"""Exact arithmetic for the paper: Laurent polynomials over F_2, the module M and the
Temperley-Lieb diagrams.

A Laurent polynomial over F_2 in the variable s is stored as the frozen set of the exponents
that occur in it.  A polynomial in t = s^2 is stored in the same way with exponents of t; the
function to_s changes the variable.  Braid words are lists of non-zero integers: k stands for
sigma_k and -k for its inverse.  The leftmost letter is the top crossing and acts last.

This is a module and is not run by itself. ../verify.py uses it for Sections 2 and 3 (Lemmas 3.2 to 3.6)
and for the knots of Theorem 1.1.
"""

ZERO = frozenset()
ONE = frozenset({0})
S1 = frozenset({1})                      # the variable s
D = frozenset({1, -1})                   # the value d = s + 1/s of a closed loop


def add(*polynomials):
    result = frozenset()
    for p in polynomials:
        result = result ^ p
    return result


def mul(p, q):
    result = set()
    for x in p:
        result ^= {x + y for y in q}
    return frozenset(result)


def power(p, n):
    result = ONE
    for _ in range(n):
        result = mul(result, p)
    return result


def shift(p, k):
    return frozenset(x + k for x in p)


def bar(p):
    """Replace the variable by its inverse."""
    return frozenset(-x for x in p)


def to_s(p):
    """Write a polynomial in t as a polynomial in s, where t = s^2."""
    return frozenset(2 * x for x in p)


def divide(p, q):
    """Return g with p = q g, or None if q does not divide p."""
    p, g, low, span = set(p), set(), min(q), max(q) - min(q)
    while p:
        m = min(p)
        if max(p) - m < span:
            return None
        g ^= {m - low}
        p ^= {m - low + x for x in q}
    return frozenset(g)


# The polynomial f = (1+t)^4 (1+t+t^2)^2, in the variable t.
F = mul(power(frozenset({0, 1}), 4), power(frozenset({0, 1, 2}), 2))

# ---------------------------------------------------------------- the module M
GRAM = [[D, ONE, ZERO], [ONE, D, ONE], [ZERO, ONE, D]]
CUP = [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]]
V0 = [ONE, D, frozenset({2})]            # v = cup_1 + d cup_2 + t cup_3


def form(y, z):
    """The sesquilinear form <y, z>, conjugate linear in y."""
    return add(*(mul(bar(y[i]), mul(GRAM[i][j], z[j])) for i in range(3) for j in range(3)))


def vadd(y, z):
    return [add(a, b) for a, b in zip(y, z)]


def scale(c, z):
    return [mul(c, a) for a in z]


def act(word, z):
    """Apply the braid word to the vector z of M: sigma_i^(+-1) acts as 1 + s^(+-1) e_i."""
    for g in reversed(word):
        i = abs(g) - 1
        z = vadd(z, scale(mul(frozenset({1 if g > 0 else -1}), form(CUP[i], z)), CUP[i]))
    return z


def chi(word):
    """chi(beta) = <cup_1, (beta - 1) cup_2>."""
    return form(CUP[0], vadd(act(word, CUP[1]), CUP[1]))


# ---------------------------------------------------------------- braid words
def reduce_word(word):
    out = []
    for g in word:
        if out and out[-1] == -g:
            out.pop()
        else:
            out.append(g)
    return out


def inverse(word):
    return [-g for g in reversed(word)]


LETTER_A = [1, -3]
LETTER_B = [2, 1, -3, -2]
# u = a^-1 b^2 a b^2 a b^3 a b^3 a b a^-1 b a^-2
U_SYLLABLES = [("a", -1), ("b", 2), ("a", 1), ("b", 2), ("a", 1), ("b", 3), ("a", 1), ("b", 3),
               ("a", 1), ("b", 1), ("a", -1), ("b", 1), ("a", -2)]


def expand(syllables):
    word = []
    for name, n in syllables:
        letter = LETTER_A if name == "a" else LETTER_B
        word += (letter if n > 0 else inverse(letter)) * abs(n)
    return reduce_word(word)


U = expand(U_SYLLABLES)


def conjugate(k):
    """The word sigma_1^k u sigma_1^-k."""
    e = 1 if k > 0 else -1
    return [e] * abs(k) + U + [-e] * abs(k)


def beta(S):
    """The product of the conjugates for the exponents in S, freely reduced."""
    return reduce_word([g for k in S for g in conjugate(k)])


def permutation_and_pairs(word):
    """Follow the strands from bottom to top.  Return the strands in their top order and the
    sum c_ab of the signs of the crossings between each pair of strands a < b."""
    place, pairs = [1, 2, 3, 4], {(a, b): 0 for a in range(1, 5) for b in range(a + 1, 5)}
    for g in reversed(word):
        i = abs(g) - 1
        pairs[tuple(sorted(place[i:i + 2]))] += 1 if g > 0 else -1
        place[i], place[i + 1] = place[i + 1], place[i]
    return place, pairs


# ---------------------------------------------------------------- Temperley-Lieb diagrams
# A diagram from m bottom points to n top points is a set of pairs; the bottom points are
# numbered 0..m-1 and the top points m..m+n-1, from left to right.
def diagram(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))


def compose(upper, lower, m, k, n):
    """Put the diagram upper (k to n) on top of lower (m to k).  Return diagram and loops."""
    partner_low, partner_up = {}, {}
    for a, b in lower:
        partner_low[a], partner_low[b] = b, a
    for a, b in upper:
        partner_up[a], partner_up[b] = b, a
    used, pairs = set(), []

    def follow(level, point):
        while True:
            if level == "low":
                point = partner_low[point]
                if point < m:
                    return point
                used.add(point - m)
                level, point = "up", point - m
            else:
                point = partner_up[point]
                if point >= k:
                    return m + point - k
                used.add(point)
                level, point = "low", point + m
    for a in range(m):
        pairs.append((a, follow("low", a)))
    for b in range(n):
        pairs.append((m + b, follow("up", k + b)))
    loops = 0
    for j in range(k):
        if j not in used:
            loops += 1
            point = j
            while point not in used:
                used.add(point)
                other = partner_up[point]
                used.add(other)
                point = partner_low[other + m] - m
    return diagram({tuple(sorted(p)) for p in pairs}), loops


def tl_mul(X, Y, m, k, n):
    """Product X Y of linear combinations of diagrams, with X on top."""
    result = {}
    for x, a in X.items():
        for y, c in Y.items():
            z, loops = compose(x, y, m, k, n)
            result[z] = add(result.get(z, ZERO), mul(mul(a, c), power(D, loops)))
    return {z: c for z, c in result.items() if c}


ID4 = diagram([(i, i + 4) for i in range(4)])
E4 = [diagram([(i, i + 1), (i + 4, i + 5)] + [(j, j + 4) for j in range(4) if j not in (i, i + 1)])
      for i in range(3)]
CUP23 = diagram([(0, 2), (3, 4), (1, 5)])            # two bottom points, cup joining 2 and 3
CAP12 = diagram([(0, 1), (2, 4), (3, 5)])            # cap joining 1 and 2, two top points
ID2 = diagram([(0, 2), (1, 3)])
E2 = diagram([(0, 1), (2, 3)])
MATCHINGS = [diagram([(0, 1), (2, 3)]), diagram([(0, 3), (1, 2)])]


def tl_braid(word, start, m):
    """The braid word applied to a combination of diagrams from m points to 4 points."""
    for g in reversed(word):
        crossing = {ID4: ONE, E4[abs(g) - 1]: frozenset({1 if g > 0 else -1})}
        start = tl_mul(crossing, start, m, 4, 4)
    return start


def inserted_tangle(word):
    """Coefficients (X, Y) of the tangle cap_12 beta cup_23 = X 1 + Y E."""
    result = tl_mul({CAP12: ONE}, tl_braid(word, {CUP23: ONE}, 2), 2, 4, 2)
    assert set(result) <= {ID2, E2}
    return result.get(ID2, ZERO), result.get(E2, ZERO)
