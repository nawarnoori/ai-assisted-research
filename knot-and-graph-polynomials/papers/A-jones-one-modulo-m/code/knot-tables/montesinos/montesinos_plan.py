# Paper A uses this for test (d), Montesinos knots. How to run it: see README.md of the paper folder.
"""Plan (slow reference version) of the search over Montesinos knots.

    python3 knot-tables/montesinos/montesinos_plan.py

A rational tangle is a piece of knot diagram with four ends, built from the empty tangle
by adding crossings on the right (horizontal twists) and at the bottom (vertical twists).
Its Kauffman bracket is a*[0] + b*[inf], where [0] is the tangle of two horizontal arcs and
[inf] the tangle of two vertical arcs, and a, b are Laurent polynomials in A.
Joining tangles side by side follows [0]+T = T and [inf]+[inf] = d*[inf], d = -A^2 - A^-2.
Closing the row gives the Montesinos link, with bracket d*alpha + beta.
The Jones polynomial of a knot is fixed by its bracket alone: V = (unit) * bracket, and
the unit is the only one for which V(1) = 1 and V'(1) = 0.

This file checks the formulas on knots whose Jones polynomial is known, and prints the
sign rule that makes tangle diagrams reduced. Polynomials are dictionaries {power of A: coefficient}.
"""
def add(p, q, shift=0, factor=1):
    r = dict(p)
    for e, c in q.items():
        r[e + shift] = r.get(e + shift, 0) + factor * c
        if r[e + shift] == 0: del r[e + shift]
    return r
def mul(p, q):
    r = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c}
D = {2: -1, -2: -1}
ONE = {0: 1}
def tangle_sum(s, t):
    """Bracket pair of the tangle s followed on its right by the tangle t."""
    (alpha, beta), (a, b) = s, t
    return mul(alpha, a), add(add(mul(alpha, b), mul(beta, a)), mul(D, mul(beta, b)))
def crossing(sign):
    return ({0: 1}, {0: 1}) if False else (({sign: 1}), ({-sign: 1}))
def rotate(t):
    return t[1], t[0]
def rational(twists):
    """Tangle from twists c1, c2, ...: c1 crossings on the right, then c2 at the bottom,
    and so on. A positive entry uses one kind of crossing, a negative entry the other."""
    t = (ONE, {})
    for i, c in enumerate(twists):
        for _ in range(abs(c)):
            s = 1 if c > 0 else -1
            if i % 2 == 0:
                t = tangle_sum(t, crossing(s))
            else:
                t = rotate(tangle_sum(rotate(t), crossing(-s)))
    return t
def closure(t):
    return add(mul(D, t[0]), t[1])
def montesinos(tangles):
    s = (ONE, {})
    for t in tangles:
        s = tangle_sum(s, t)
    return closure(s)
def jones(bracket):
    """Jones polynomial {power of t: coefficient} of a knot from its bracket, or None if
    the bracket is not that of a knot (number of components other than one)."""
    if abs(sum(bracket.values())) != 1:
        return None
    low = min(bracket)
    if any((e - low) % 4 for e in bracket):
        return None
    sign = sum(bracket.values())
    # In t = A^-4 the bracket is sign * t^k * V; V'(1) = 0 fixes k.
    powers = {-(e - low) // 4: sign * c for e, c in bracket.items()}
    k = sum(e * c for e, c in powers.items())
    return {e - k: c for e, c in powers.items()}
def show(v):
    return " ".join("%+dt^%d" % (c, e) for e, c in sorted(v.items()))
if __name__ == "__main__":
    for twists in ([1, 1], [1, -1], [2, 1], [2, -1]):
        a, b = rational(twists)
        print("tangle", twists, "terms in a:", len(a), "terms in b:", len(b))
    def column(n):       # n crossings in a vertical column, the piece of a pretzel knot
        return rational([1, n - 1]) if n > 0 else rational([-1, n + 1])
    for name, cols in (("pretzel (-2,3,3) = torus knot T(3,4), expect t^3+t^5-t^8 or its mirror", (-2, 3, 3)),
                       ("pretzel (-2,3,5) = torus knot T(3,5), expect t^4+t^6-t^10 or its mirror", (-2, 3, 5)),
                       ("pretzel (-2,3,7), expect t^5+t^7-t^11+t^12-t^13 or its mirror", (-2, 3, 7)),
                       ("pretzel (1,1,1) = trefoil, expect t+t^3-t^4 or its mirror", (1, 1, 1)),
                       ("pretzel (3,-3,3)", (3, -3, 3))):
        print(name); print("   ", show(jones(montesinos([column(n) for n in cols]))))
