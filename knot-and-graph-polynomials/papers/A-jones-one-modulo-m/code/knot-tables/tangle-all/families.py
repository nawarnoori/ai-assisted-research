# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Write the list of tangle families tested at every crossing by reference.py and by the
Rust program tangle-all.

    python3 knot-tables/tangle-all/families.py C > families_C.txt

A family is a rational tangle word with one free slot whose length n runs over all
integers. Two kinds are listed:
  O (free slot outermost):  the fixed prefix has at most C crossings; the family is
                            prefix, then n twists on the free side;
  I (free slot innermost):  n twists starting from F (side h) or E (side v), then a fixed
                            suffix of at most C crossings.
Every rational tangle whose word has all slots but the last, or all slots but the first,
adding up to at most C crossings lies in one of these families. Families that give the
same set of tangles are listed once (the labels are Conway fractions, which
check_basics.py confirms are faithful).

In terms of brackets, every family is  B(n) = r . W . M^n . u  where r = (P_F, P_E) is the
site, M is the matrix H or V of the free side, and W (a 2 x 2 matrix) and u (a column)
are fixed. For O families W is the identity and u is the prefix's (alpha, beta); for I
families u is F or E and W is the suffix's matrix.

Output, one family per line, fields separated by ';':
  index; kind; side; word with the free slot written as h* or v*; u; W
where a polynomial is written "low:c0,c1,..." (coefficients of A^low, A^(low+1), ...),
"0" for zero, u as two polynomials separated by '|', and W as four (row by row).
"""
import sys
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import tangles as T


def words_up_to(total, first_side=None):
    """All words of total crossing count 1..total, optionally with a given first side."""
    result = []

    def extend(word, left, side):
        for n in range(1, left + 1):
            for sign in (1, -1):
                new = word + [(side, sign * n)]
                result.append(new)
                extend(new, left - n, "v" if side == "h" else "h")

    for side in ("hv" if first_side is None else first_side):
        extend([], total, side)
    return result


def mobius(word):
    """Integer matrix of the fraction map of the word's slots (h^a: x+a, v^a: x/(1+ax))."""
    g = (1, 0, 0, 1)
    for side, a in word:
        m = (1, a, 0, 1) if side == "h" else (1, 0, a, 1)
        # g := m * g  (the slot acts after what came before)
        g = (m[0] * g[0] + m[1] * g[2], m[0] * g[1] + m[1] * g[3],
             m[2] * g[0] + m[3] * g[2], m[2] * g[1] + m[3] * g[3])
    return g


def inner_key(side, suffix):
    """Label of the family {free slot of length n on `side`, then suffix}."""
    p, q, r, s = mobius(suffix)
    if side == "h":                     # set {g(n)} = {g T^n (0)}; T^k changes q by kp, s by kr
        if r == 0:
            return ("rows", "h")
        if r < 0:
            p, q, r, s = -p, -q, -r, -s
        k = -(s // r)
        return ("I", "h", p, q + k * p, r, s + k * r)
    if s == 0:                          # set {g(1/n)}; S^k changes p by kq, r by ks
        return ("rows", "v")
    if s < 0:
        p, q, r, s = -p, -q, -r, -s
    k = -(r // s)
    return ("I", "v", p + k * q, q, r + k * s, s)


def outer_key(side, prefix):
    x = T.fraction(prefix) if prefix else (Fraction(0) if side == "h" else "inf")
    if side == "v":
        x = "inf" if x == 0 else (Fraction(0) if x == "inf" else 1 / x)
    if x == "inf":
        return None                     # twisting E horizontally only adds kinks
    if x.denominator == 1:
        return ("rows", side)
    return ("O", side, x - (x.numerator // x.denominator))


def poly_text(p):
    if not p:
        return "0"
    low, high = min(p), max(p)
    return "%d:%s" % (low, ",".join(str(p.get(e, 0)) for e in range(low, high + 1)))


def matrix_of(word):
    """2 x 2 matrix (over Laurent polynomials) of the slots of `word`, innermost first."""
    m = ((T.mono(0), {}), ({}, T.mono(0)))
    for side, n in word:
        t = T.twist_matrix(side, n)
        for _ in range(abs(n)):
            m = tuple(tuple(T.padd(T.pmul(t[i][0], m[0][j]), T.pmul(t[i][1], m[1][j])) for j in range(2)) for i in range(2))
    return m


def main():
    c = int(sys.argv[1])
    seen = {}
    lines = []
    identity = ((T.mono(0), {}), ({}, T.mono(0)))

    def emit(key, kind, side, text, u, w):
        if key is None or key in seen:
            return
        seen[key] = len(lines)
        lines.append("%d;%s;%s;%s;%s|%s;%s" % (len(lines), kind, side, text, poly_text(u[0]), poly_text(u[1]),
                                               "|".join(poly_text(w[i][j]) for i in range(2) for j in range(2))))

    # Rows first, so that they keep the simplest labels.
    emit(("rows", "h"), "O", "h", "h*", T.F, identity)
    emit(("rows", "v"), "O", "v", "v*", T.E, identity)
    candidates = words_up_to(c)
    candidates.sort(key=lambda w: (sum(abs(n) for _, n in w), len(w)))
    for prefix in candidates:
        for side in "hv":
            if prefix[-1][0] == side:
                continue
            emit(outer_key(side, prefix), "O", side, T.word_text(prefix) + " " + side + "*", T.vector(prefix), identity)
    for suffix in candidates:
        side = "v" if suffix[0][0] == "h" else "h"
        start = T.F if side == "h" else T.E
        emit(inner_key(side, suffix), "I", side, side + "* " + T.word_text(suffix), start, matrix_of(suffix))
    print("\n".join(lines))
    print("families:", len(lines), file=sys.stderr)


if __name__ == "__main__":
    main()
