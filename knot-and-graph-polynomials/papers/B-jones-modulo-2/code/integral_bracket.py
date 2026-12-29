"""Test the formula for the bracket over the integers in Remark 6.1(4) of the paper.

For some n and S the bracket of the drawn diagram K(n, S), computed by state_sum.py, is compared with
(1 - A^-4) A^-n (delta^2 - 1) (1 + chi) - (A^4 + A^-4) (-A^3)^n, divided by delta = -(A^2 + A^-2).
Here chi is computed over the integers from the matrices of the braid. The formula is proved in Lean
(trace_knotWord); this is only a test.   Usage: python3 -I code/integral_bracket.py
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import diagrams                                                # noqa: E402
import state_sum                                               # noqa: E402
from algebra import beta                                       # noqa: E402


def add(p, q, k=1):
    r = dict(p)
    for e, c in q.items():
        r[e] = r.get(e, 0) + k * c
    return {e: c for e, c in r.items() if c}


def mul(p, q):
    r = {}
    for e, c in p.items():
        for f, d in q.items():
            r[e + f] = r.get(e + f, 0) + c * d
    return {e: c for e, c in r.items() if c}


ONE, DELTA = {0: 1}, {2: -1, -2: -1}
GRAM = [[DELTA, ONE, {}], [ONE, DELTA, ONE], [{}, ONE, DELTA]]


def pair(i, z):
    """The product of row i of the Gram matrix with the vector z."""
    r = {}
    for j in range(3):
        r = add(r, mul(GRAM[i][j], z[j]))
    return r


def chi(word):
    """<cup_1, (beta - 1) cup_2>, where sigma_i = A + A^-1 e_i and e_i z = <cup_i, z> cup_i."""
    z = [{}, ONE, {}]
    for g in reversed(word):
        i, e = abs(g) - 1, 1 if g > 0 else -1
        w = pair(i, z)
        z = [mul({e: 1}, x) for x in z]
        z[i] = add(z[i], mul({-e: 1}, w))
    return pair(0, [z[0], add(z[1], ONE, -1), z[2]])


tests = 0
for n in range(5):
    for S in ([], [0], [1], [-2], [2, 3], [-1, 1]):
        code, components, writhe, planar = diagrams.planar_code(*diagrams.diagram(n, S))
        left = mul(DELTA, state_sum.bracket(code))
        factor = mul(mul(add(ONE, {-4: -1}), {-n: 1}), add(mul(DELTA, DELTA), ONE, -1))
        right = add(mul(factor, add(ONE, chi(beta(S)))), mul({4: 1, -4: 1}, {3 * n: (-1) ** n}), -1)
        if left != right or components != 1 or not planar:
            sys.exit("FAIL n = %d, S = %s" % (n, S))
        tests += 1
print("the formula over the integers agrees with the state sum for", tests, "diagrams")
