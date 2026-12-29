# Paper A uses this for test (e), the search through the Burau representation. How to run it: see README.md of the paper folder.
"""Independent check of one line printed by burau-order.

    python3 knot-tables/burau/check_order_hit.py P WORD

WORD is a braid word in a, b, c (generators of the 4-strand braid group) and A, B, C
(their inverses). The script builds the reduced Burau matrix modulo P with plain
dictionary arithmetic, and looks for the smallest n up to 2000 for which the n-th power
is t^k times the identity. It also says whether the same happens modulo 127; if it does
not, the braid is not a root of a power of the full twist, and then (word^(4n)) times a
power of the full twist is a non-trivial braid whose matrix is the identity modulo P.
"""
import sys
def mul(x, y, p):
    out = {}
    for e1, c1 in x.items():
        for e2, c2 in y.items():
            v = (out.get(e1 + e2, 0) + c1 * c2) % p
            if v: out[e1 + e2] = v
            else: out.pop(e1 + e2, None)
    return out
def add(x, y, p):
    out = dict(x)
    for e, c in y.items():
        v = (out.get(e, 0) + c) % p
        if v: out[e] = v
        else: out.pop(e, None)
    return out
def matmul(m, n, p):
    return [[{} if False else _entry(m, n, i, j, p) for j in range(3)] for i in range(3)]
def _entry(m, n, i, j, p):
    total = {}
    for k in range(3):
        total = add(total, mul(m[i][k], n[k][j], p), p)
    return total
def generators(p):
    one, t, mt, ti, mti, zero = {0: 1}, {1: 1}, {1: p - 1}, {-1: 1}, {-1: p - 1}, {}
    return {
        "a": [[mt, one, zero], [zero, one, zero], [zero, zero, one]],
        "A": [[mti, ti, zero], [zero, one, zero], [zero, zero, one]],
        "b": [[one, zero, zero], [t, mt, one], [zero, zero, one]],
        "B": [[one, zero, zero], [one, mti, ti], [zero, zero, one]],
        "c": [[one, zero, zero], [zero, one, zero], [zero, t, mt]],
        "C": [[one, zero, zero], [zero, one, zero], [zero, one, mti]],
    }
def matrix(word, p):
    g = generators(p)
    m = [[{0: 1} if i == j else {} for j in range(3)] for i in range(3)]
    for letter in word:
        m = matmul(m, g[letter], p)
    return m
def scalar_power(m):
    """k if the matrix is t^k times the identity, else None."""
    if any(m[i][j] for i in range(3) for j in range(3) if i != j): return None
    if not (m[0][0] == m[1][1] == m[2][2]) or len(m[0][0]) != 1: return None
    (k, c), = m[0][0].items()
    return k if c == 1 else None
def order(word, p, limit=2000):
    m = matrix(word, p); power = m
    for n in range(1, limit + 1):
        k = scalar_power(power)
        if k is not None:
            return n, k
        power = matmul(power, m, p)
    return None
if __name__ == "__main__":
    p, word = int(sys.argv[1]), sys.argv[2]
    print("modulo %d: (n, k) with word^n = t^k * identity:" % p, order(word, p))
    print("modulo 127 (up to n = 60):", order(word, 127, 60))
