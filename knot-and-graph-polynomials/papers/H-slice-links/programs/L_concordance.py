"""The two concordant links M and M' of Section 13.3 (Eisermann's Question 7.10): the order of the Jones polynomial at t = -1 is 2 for M and 1 for M'.
Every Jones polynomial is computed twice: from the Kauffman bracket (T5_lib) and from the trace formula of Lemma 2.2, up to a unit.
The nullity is the rank of the space of rational Fox colourings minus 1. K(1,-8) is the link of Sakuma, Example 1.5.
Needs the program T5_bracket, which verify.py compiles. usage: python3 L_concordance.py"""
from fractions import Fraction
import S2_links, T5_lib as T


def add(p, q, c=1, e=0):
    for k, v in q.items():
        p[k + e] = p.get(k + e, 0) + c * v
        if not p[k + e]: del p[k + e]


def trace_formula(w, n):                # the sum in Lemma 2.2, exponents of t; U_i = 1 - h_i, U_i^-1 = 1 - h_i/t
    total = {}
    for I in range(0, 1 << n, 2):
        v = {I: {0: 1}}
        for g in reversed(w):
            a, b, e = 1 << (abs(g) - 1), 1 << abs(g), 0 if g > 0 else -1; r = {J: dict(p) for J, p in v.items()}
            for J, p in v.items():
                if bool(J & a) != bool(J & b):
                    for K in (a, b): add(r.setdefault(J & ~(a | b) | K, {}), p, -1, e + (1 if J & a else 0))
            v = r
        add(total, v.get(I, {}), 1, bin(I).count('1'))
    return total


def same(p, q):                         # p (exponents of t) and V (exponents of s) agree up to a unit and t -> 1/t
    p = [(2 * e, c) for e, c in sorted(p.items())]; ok = False
    for z in (sorted(q.items()), sorted((-e, c) for e, c in q.items())):
        for sign in (1, -1): ok |= [(e - p[0][0], c) for e, c in p] == [(e - z[0][0], sign * c) for e, c in z]
    return ok


def nullity(w, n):                      # a crossing maps the colours (a, b) to (2a-b, a) or (b, 2b-a)
    v = [[int(i == j) for j in range(n)] for i in range(n)]
    for g in w:
        i = abs(g) - 1; a, b = v[i], v[i + 1]
        v[i:i + 2] = [[2 * x - y for x, y in zip(a, b)], a] if g > 0 else [b, [2 * y - x for x, y in zip(a, b)]]
    m = [[Fraction(v[i][j] - (i == j)) for j in range(n)] for i in range(n)]; rank = 0
    for c in range(n):
        k = next((r for r in range(rank, n) if m[r][c]), None)
        if k is None: continue
        m[rank], m[k] = m[k], m[rank]
        for r in range(rank + 1, n): f = m[r][c] / m[rank][c]; m[r] = [x - f * y for x, y in zip(m[r], m[rank])]
        rank += 1
    return n - rank - 1


def show(name, w, n):
    d = T.braid(n, w)
    V = T.jones(T.brackets([('x', d)])['x'], T.link_data(d)[1]); W, order = V, 0
    while True:                         # division by t+1 = s^2+1, exact
        q = T.divide(W, {2: 1, 0: 1})
        if q is None: break
        W, order = q, order + 1
    value = {k: sum(c for e, c in W.items() if e % 4 == k) for k in range(4)}      # s = i
    print(name, '| strands', n, '| letters', len(w), '| components', T.trace(d)[0], '| nullity', nullity(w, n), '| order', order, '| V/(t+1)^order at s = i: (%d, %d)' % (value[0] - value[2], value[1] - value[3]), '| trace formula agrees', same(trace_formula(w, n), V))
    print('   exponents of s and coefficients of V:', ' '.join('%d:%d' % z for z in sorted(V.items())))
    return V


def reduce(w):
    r = []
    for g in w: r.pop() if r and r[-1] == -g else r.append(g)
    return r


beta = [1] * 12 + [-2, -1] * 6; gamma = [3, -2, -2]; back = [-g for g in reversed(gamma)]
if __name__ == '__main__':
    trefoil = show('closure of sigma_1^3', [1, 1, 1], 2)
    M = show('M', beta, 3)
    print('V_M = t^-6 (1+t^5)(1+t^7):', M == {-12: 1, -2: 1, 2: 1, 12: 1})
    show("M'", beta + gamma + [3] + back, 4)
    print('without the letter s_3 the added part is trivial in the free group:', reduce(gamma + back) == [])
    p = [1, 2, 3, 4]                    # the strands at the four places after beta and gamma
    for g in beta + gamma: i = abs(g) - 1; p[i], p[i + 1] = p[i + 1], p[i]
    print('strands at the places after beta and gamma:', *p)
    show('M and a split circle', beta, 4); show("M' and a split circle", beta + gamma + [3] + back, 5)
    hopf = [2, 1, 3, 2] * 2
    K = show('K(1,-8)', hopf + [1] + [-3] * 8, 4); print('V of the mirror image of K(1,-8) is V_M:', {-e: c for e, c in K.items()} == M)
    for name, w, n in (('M', beta, 3), ("M'", beta + gamma + [3] + back, 4), ('K(1,-8)', hopf + [1] + [-3] * 8, 4)): lk = S2_links.Link(T.braid(n, w)).lk(); print('linking numbers of', name, lk[0][1], lk[0][2], lk[1][2])
