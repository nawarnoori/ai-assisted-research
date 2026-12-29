"""The torus links T(n, m*n), closures of the m-th power of the full twist on n strands (Section 5).

The program uses the closed formula
    delta * V  =  unit * sum over p of  mult(n, p) * A^(m p (p+2)) * [p+1],
where delta = -A^2 - A^-2, p runs over 0 <= p <= n with p = n modulo 2, the number
mult(n, p) = C(n, (n-p)/2) - C(n, (n-p)/2 - 1) is the multiplicity of the (p+1)-dimensional representation in
the n-th tensor power of the 2-dimensional one, and [p+1] = A^(2p) + A^(2p-4) + ... + A^(-2p).
For each link it prints d (from 3-colourings and again from the value at the sixth root of unity), the
order k and the level.

Usage: python3 torus_links.py MAX_N MAX_M        all n up to MAX_N and m up to MAX_M
       python3 torus_links.py even MAX_N         T(n, n) for even n up to MAX_N, short table
"""
import sys
from math import comb
def colour_d(n, word):
    cols = []
    for b in range(n):
        v = [0] * n; v[b] = 1
        for w in word:
            i = abs(w) - 1; a, c = v[i], v[i + 1]
            if w > 0: v[i], v[i + 1] = c, (-a - c) % 3
            else: v[i], v[i + 1] = (-a - c) % 3, a
        cols.append(v)
    m = [[(cols[c][r] - (1 if r == c else 0)) % 3 for c in range(n)] for r in range(n)]
    rank = 0
    for c in range(n):
        p = next((r for r in range(rank, n) if m[r][c]), None)
        if p is None: continue
        m[rank], m[p] = m[p], m[rank]
        inv = 1 if m[rank][c] == 1 else 2
        m[rank] = [x * inv % 3 for x in m[rank]]
        for r in range(n):
            if r != rank and m[r][c]:
                f = m[r][c]; m[r] = [(x - f * y) % 3 for x, y in zip(m[r], m[rank])]
        rank += 1
    return n - rank - 1

def v3(a):
    if a == 0: return 10 ** 6
    k = 0
    while a % 3 == 0: a //= 3; k += 1
    return k

def torus_P(n, m):
    """delta * V up to a unit, as {exponent of A: coefficient}."""
    P = {}
    for p in range(n % 2, n + 1, 2):
        j = (n - p) // 2
        mult = comb(n, j) - (comb(n, j - 1) if j >= 1 else 0)
        for i in range(p + 1):
            e = m * p * (p + 2) + 2 * (p - 2 * i)
            P[e] = P.get(e, 0) + mult
    return {e: c for e, c in P.items() if c}

def expand(P):
    """Coefficients c_j of A^(-e0) P as a polynomial in y = A^4, in powers of y + 1."""
    e0 = min(P)
    assert all((e - e0) % 4 == 0 for e in P)
    W = [0] * ((max(P) - e0) // 4 + 1)
    for e, c in P.items(): W[(e - e0) // 4] = c
    out = []
    while W:
        for i in range(len(W) - 2, -1, -1): W[i] -= W[i + 1]
        out.append(W.pop(0))
    return out

def lm_d(P):
    """d from the value at y = primitive sixth root of unity (minus 1 for the factor delta)."""
    e0 = min(P); a = b = 0   # value a + b*y with y^2 = y - 1
    pw = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    for e, c in P.items():
        u, v = pw[((e - e0) // 4) % 6]; a += c * u; b += c * v
    if a == 0 and b == 0: return None
    val = 0
    while a % 3 == 0 and b % 3 == 0: a //= 3; b //= 3; val += 2
    if (a - b) % 3 == 0: val += 1
    return val - 1

def even_table(max_n):
    """T(n, n) for even n; d comes from the value at the sixth root of unity."""
    print("n d k level d-level d-k")
    for n in range(2, max_n + 1, 2):
        P = torus_P(n, 1); c = expand(P); d = lm_d(P)
        level = min(j + 2 * v3(a) for j, a in enumerate(c)) - 1
        k = next(j for j, a in enumerate(c) if a % 3) - 1
        print(n, d, k, level, d - level, d - k)

if __name__ == "__main__":
    if sys.argv[1] == "even":
        even_table(int(sys.argv[2])); sys.exit()
    max_n = int(sys.argv[1]); max_m = int(sys.argv[2])
    print("n m crossings components d d_from_sixth_root k level deficit(d-level)  v3 of c_0..c_(d+1) of V")
    for n in range(2, max_n + 1):
        for m in range(1, max_m + 1):
            P = torus_P(n, m)
            c = expand(P)             # coefficients of delta*V; those of V are shifted by one
            d = colour_d(n, list(range(1, n)) * (m * n))
            dl = lm_d(P)
            level = min(j + 2 * v3(a) for j, a in enumerate(c)) - 1
            k = next(j for j, a in enumerate(c) if a % 3) - 1
            vals = ["-" if a == 0 else str(v3(a)) for a in c[1:d + 3]]
            print(n, m, m * n * (n - 1), n, d, dl, k, level, d - level, " ", ",".join(vals), "" if d == dl else "MISMATCH")
