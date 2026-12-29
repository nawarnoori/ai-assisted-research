"""Turn the coincidences of D8_search_unipotent.py into unipotent matrices modulo 2.

For every braid g (a word in the free group N) that fixes the line of e = cup1+d.cup2+t.cup3
the script finds the units on e and on (e-perp)/e, makes a unipotent braid from g
(g itself if the units agree, otherwise the commutator of sigma_1 and g), and prints
F(g) = <cup1, g cup2> - 1 as a polynomial in t. By the argument in the report the set of
all F is an ideal, so the greatest common divisor of the values found generates a part of it.
Usage: python3 -I D8_unipotents.py DEPTH

Used in: Section 4, the search that found the braid u. The proof does not depend on the search.
"""
import sys, io, contextlib
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import D8_search_unipotent as S
# Laurent polynomials over F2 in s: (shift, mask), normalised with mask odd or zero
def L(sh, m):
    if not m: return (0, 0)
    k = (m & -m).bit_length() - 1
    return (sh + k, m >> k)
def add(x, y):
    if not x[1]: return y
    if not y[1]: return x
    m = min(x[0], y[0])
    return L(m, (x[1] << (x[0]-m)) ^ (y[1] << (y[0]-m)))
def pm(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def mul(x, y): return L(x[0]+y[0], pm(x[1], y[1]))
def dm(a, b):
    q = 0; n = b.bit_length()
    while a.bit_length() >= n:
        k = a.bit_length() - n; q ^= 1 << k; a ^= b << k
    return q, a
def gcd(a, b):
    while b: a, b = b, dm(a, b)[1]
    return a
ZERO, ONE, SS = (0, 0), (0, 1), (1, 1)
D = (-1, 0b101)
GRAM = [[D, ONE, ZERO], [ONE, D, ONE], [ZERO, ONE, D]]
def gen(i):
    j = abs(i) - 1; c = (1 if i > 0 else -1, 1)
    M = [[ONE if r == k else ZERO for k in range(3)] for r in range(3)]
    for k in range(3): M[j][k] = add(M[j][k], mul(c, GRAM[j][k]))
    return M
def mm(A, B):
    R = [[ZERO]*len(B[0]) for _ in A]
    for i in range(len(A)):
        for j in range(len(B[0])):
            v = ZERO
            for k in range(len(B)): v = add(v, mul(A[i][k], B[k][j]))
            R[i][j] = v
    return R
GENS = {i: gen(i) for i in (1, 2, 3, -1, -2, -3)}
I3 = [[ONE if r == k else ZERO for k in range(3)] for r in range(3)]
def mat(w):
    M = I3
    for g in w: M = mm(M, GENS[g])
    return M
def form(y, z):
    r = ZERO
    for i in range(3):
        yb = L(-(y[i][0] + y[i][1].bit_length() - 1), int(bin(y[i][1])[:1:-1], 2)) if y[i][1] else ZERO
        for j in range(3): r = add(r, mul(yb, mul(GRAM[i][j], z[j])))
    return r
def col(M, z): return [r[0] for r in mm(M, [[c] for c in z])]
E = [ONE, D, (2, 1)]
def tpoly(x):
    if not x[1]: return "0"
    e = [x[0] + k for k in range(x[1].bit_length()) if x[1] >> k & 1]
    return " + ".join(f"t^{k//2}" if k % 2 == 0 else f"t^({k}/2)" for k in e)
def factor(m):
    out = []; d = 2
    while m.bit_length() > 1:
        if 2*(d.bit_length()-1) > m.bit_length()-1: out.append(m); break
        q, r = dm(m, d)
        if r == 0: out.append(d); m = q
        else: d += 1
    return [bin(x)[2:] for x in out]
def int_t(x):  # mask in t from mask in s (even powers only)
    return int("".join(bin(x)[2:][::2]), 2) if x else 0
def expand(ab):
    w = []
    for g in ab: w += S.G[g]
    out = []
    for g in w:
        if out and out[-1] == -g: out.pop()
        else: out.append(g)
    return out
def is_unipotent(M):
    if col(M, E) != E: return False
    c1 = col(M, [ONE, ZERO, ZERO])
    diff = [add(c1[0], ONE), c1[1], c1[2]]        # must be a multiple of e: diff = q*e
    return [mul(diff[0], c) for c in E] == diff
inv = S.inv
if __name__ == "__main__":
    depth = int(sys.argv[1])
    e = S.norm((0b10, 0b101, 0b1000)); seen = {e: ()}; front = [e]; words = []
    for dep in range(depth):
        new = []
        for v in front:
            w = seen[v]
            for g in S.G:
                if w and w[0] == -g: continue
                u = S.norm(S.word(v, S.G[g])); nw = (g,) + w
                if u in seen: words.append([-x for x in reversed(seen[u])] + list(nw))
                else: seen[u] = nw; new.append(u)
        front = new
    G0 = 0; best = {}
    for ab in words:
        g = expand(ab); M = mat(g)
        kind = "itself"
        if not is_unipotent(M):
            g2 = [1] + g + [-1] + inv(g); g = []
            for x in g2:
                if g and g[-1] == -x: g.pop()
                else: g.append(x)
            M = mat(g); kind = "commutator"
            if not is_unipotent(M): print("not unipotent?", ab); continue
        F = add(col(M, [ZERO, ONE, ZERO]) and form([ONE, ZERO, ZERO], col(M, [ZERO, ONE, ZERO])), ONE)
        p = int_t(F[1]); G0 = gcd(G0, p)
        if (p not in best or len(best[p][0]) > len(g)): best[p] = (g, ab, kind, F)
    for p, (g, ab, kind, F) in sorted(best.items(), key=lambda x: (x[0].bit_length(), len(x[1][0])))[:25]:
        print("deg", p.bit_length()-1, "factors", factor(p), kind, "ab-word", ab, "crossings", len(g), "low exponent", F[0]/2)
    print("coincidences", len(words), "gcd", bin(G0), "factors", factor(G0))
    p = min((q for q in best if q), key=lambda q: (q.bit_length(), len(best[q][0]))); print(best[p][0])
