"""Build the knots K(n, w) of the modulo 2 theorem as planar diagrams and predict V modulo 2.

K(n, w): the closure of (X^n . clasp . T_w) on two strands, where
  T_w  = cap(1,2) . beta_w . cup(2,3), a two-strand tangle made from a 4-strand braid,
  beta_w = product over the exponents k of w of s1^-k' u s1^k' (u = braid U below),
  clasp = two crossings turned by a quarter turn, X^n = n crossings of the other sign.
With n = "x4" the four crossings have the first sign (all eight classes are then reached).
Usage: python3 -I D8_diagrams.py COUNT SEED > file       one line: name | PD code | predicted V modulo 2

Used in: the tests of Section 4 (first research version of the diagrams).
"""
import sys, random, json
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import D8_unipotents as M, D8_search_unipotent as S
from D8_unipotents import ONE, ZERO, D, add, mul
U = M.expand([-1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, -1, 2, -1, -1])   # first letter is applied last
def beta(ks):
    w = []
    for k in ks: w += [1 if k > 0 else -1] * abs(k) + U + [-1 if k > 0 else 1] * abs(k)
    out = []
    for g in w:
        if out and out[-1] == -g: out.pop()
        else: out.append(g)
    return out
def morse(ks, n):
    """Events from bottom to top: ('cup', i), ('cap', i), ('x', i, sign); positions from 1."""
    ev = [("cup", 1), ("cup", 2)]                    # strands: p q q' p'
    ev += [("cup", 2)] + [("x", abs(g), 1 if g > 0 else -1) for g in reversed(beta(ks))] + [("cap", 1)]
    ev += [("cup", 3), ("x", 2, 1), ("x", 2, 1), ("cap", 1)]      # clasp: quarter turn of two crossings
    ev += [("x", 1, -1 if n > 0 else 1)] * abs(n)
    return ev + [("cap", 2), ("cap", 1)]
def pd(ev):
    """Planar diagram code (X[a,b,c,d]: a = incoming under strand, then counterclockwise)."""
    nxt = [0]; par = []
    def new(): par.append(len(par)); return len(par) - 1
    def find(x):
        while par[x] != x: x = par[x]
        return x
    st = []; xs = []
    for e in ev:
        i = e[1] - 1
        if e[0] == "cup": a = new(); st[i:i] = [a, a]
        elif e[0] == "cap": a, b = st[i], st[i+1]; par[find(a)] = find(b); del st[i:i+2]
        else:
            bl, br = st[i], st[i+1]; tl, tr = new(), new(); st[i], st[i+1] = tl, tr
            xs.append((bl, br, tr, tl, e[2]))        # counterclockwise from bottom left
    assert not st
    xs = [tuple(find(q) for q in x[:4]) + (x[4],) for x in xs]
    # each arc has two ends; walk along the knot
    ends = {}
    for c, x in enumerate(xs):
        for j in range(4): ends.setdefault(x[j], []).append((c, j))
    assert all(len(v) == 2 for v in ends.values())
    lab = {}; order = {}; arc = xs[0][0]; pos = (0, 0); k = 0      # enter crossing 0 at its bottom left
    entered = {}
    while (pos not in entered):
        k += 1; entered[pos] = k; lab[xs[pos[0]][pos[1]]] = k
        out = (pos[0], (pos[1] + 2) % 4); a = xs[out[0]][out[1]]
        e = ends[a]; pos = e[0] if e[1] == out else e[1]
    assert k == 2 * len(xs), "not a knot"
    code = []; wr = 0
    for c, x in enumerate(xs):
        under = (1, 3) if x[4] > 0 else (0, 2)       # sign + : over strand from bottom left to top right
        over = (0, 2) if x[4] > 0 else (1, 3)
        j = under[0] if (c, under[0]) in entered else under[1]
        code.append([lab[x[(j + r) % 4]] for r in range(4)])
        o = over[0] if (c, over[0]) in entered else over[1]
        wr += 1 if (o - j) % 4 == 3 else -1            # over strand comes from the right of ... : checked against V below
    return code, wr
def predict(ks, n):
    """V modulo 2 up to a power of t: normalised closure from the 2 x 2 rule, as set of exponents from 0."""
    w = ZERO
    F = (-8, M.pm(M.pm(0b101, 0b101), M.pm(M.pm(0b101, 0b101), 0b10101)))   # t^-4 (1+t)^4 (1+t+t^2), in s
    for k in ks: w = add(w, (SIGN * 2 * k, 1))
    f = add(ONE, mul(F, w)); g = M.dm(mul(F, w)[1], 0b101)[0]; g = (mul(F, w)[0] + 1, g) if g else ZERO   # g = (f-1)/d
    # outer tangle: clasp = quarter turn of (1+s e)^2, then n crossings
    def st(p, q): return (mul(p[0], q[0]), add(add(mul(p[0], q[1]), mul(p[1], q[0])), mul(D, mul(p[1], q[1]))))
    x = (ONE, (1, 1)); X = (ONE, (-1, 1)); R = st(x, x); R = (R[1], R[0])
    for _ in range(abs(n)): R = st(R, X if n > 0 else x)
    Z = st(R, (f, g))
    return add(mul(Z[0], D), Z[1])
SIGN = 1
if __name__ == "__main__":
    count, seed = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed)
    # exponent sign: conjugation by s1^k multiplies F by t^(SIGN*k); read off from the matrices
    f1 = add(M.form([ONE, ZERO, ZERO], M.col(M.mat(beta([1])), [ZERO, ONE, ZERO])), ONE); SIGN = 1 if f1[0] == -6 else -1
    assert f1[0] in (-6, -10)
    for r in range(count):
        ks = [] if r == 0 else sorted(rnd.sample(range(-3, 4), rnd.choice([1, 1, 2])))
        n = rnd.choice([0, 1, 2, 3, 4, 5, -1, -4]); code, wr = pd(morse(ks, n)); P = predict(ks, n)
        print(json.dumps({"n": n, "k": ks, "pd": code, "crossings": len(code), "writhe": wr, "predicted": bin(P[1])[2:][::-1]}))
