# Used for: Theorem thm:better and Appendix sec:cases.
# Build and run: see README.md of the folder code.
"""D12b: check of Theorem A' (section 10 of D12-two-step-bound.md).

Theorem A' is Theorem A with case I3 used whenever one of the two chain ends has a path of at
least three tree edges, and with a finer treatment of the remaining case, where both paths have
exactly two tree edges: P1 = {w, y1}, P2 = {w, y2}. The weights are t = 1000/1677,
b = 2000/1677, g = 263/250. Everything else (the pictures, the cluster lemma, the way every
identity, rank loss and vertex count is tested) is taken from D12_check.py.
Run: python3 D12b_check.py exhaustive N | random SEED COUNT | planted SEED COUNT | lists FILE...
"""
import sys
from fractions import Fraction as Fr
import D12_check as c

c.T_, c.B_, c.G_ = Fr(1000, 1677), Fr(2000, 1677), Fr(263, 250)
c.A_ = 1 / (c.T_ * c.B_**2 * c.G_**2)
old_case_terms = c.case_terms
need = c.need

c.WORST.update({
    'T.a2': [(3, 5, 5), (4, 5, 5), (3, 4, 4)],
    'T.a3': [(2, 3, 4), (4, 5, 6), (3, 4, 4)],
    'N.a1': [(2, 4, 5), (4, 5, 5)],
    'N.a2': [(2, 3, 5), (4, 5, 5), (4, 5, 5)],
    'N.c':  [(2, 3, 5), (3, 5, 5), (3, 5, 3)],
})

def case_terms(g, w, Bset, x, ei, ej):
    deg = lambda y: len(c.NY(g, y))
    dx = lambda v: len(c.NX(g, v))
    if not (deg(ei) == 2 and deg(ej) == 2): return old_case_terms(g, w, Bset, x, ei, ej)
    u = min(c.NY(g, ei) - {x}); u2 = min(c.NY(g, ej) - {x})
    if dx(u) == 2 or dx(u2) == 2: return old_case_terms(g, w, Bset, x, ei, ej)
    P, P2 = c.NX(g, u) - {ei}, c.NX(g, u2) - {ej}
    k, k2 = len(P), len(P2)
    need(w is not None and w in P and w in P2, 'w not on both paths')
    R = c.delete(g, xs=[x, u, u2], ys=[ei, ej])
    need(c.rank(R) <= c.rank(g) - 2, 'rank of R')
    if max(k, k2) >= 3:                           # case I3, used from the longer end
        if k < k2: return None
        t1 = c.del_Ny(c.del_Nx(g, u), ej)
        t2 = c.del_Nx(c.delete(g, xs=[u]), x)
        return 'I3', [(+1, t1, (2, 3, k + 2)), (-1, t2, (1, 2, 2))]
    y1, y2 = min(P - {w}), min(P2 - {w})
    dw = len(c.NY(R, w))
    if dw == 0: return old_case_terms(g, w, Bset, x, ei, ej)          # I4.0
    Rw = c.delete(R, ys=[w])
    if y1 == y2:                                  # the twin case
        y = y1; dy = len(c.NY(R, y))
        need(dy >= 1, 'twin: dy = 0')
        if dy >= 2: return old_case_terms(g, w, Bset, x, ei, ej)      # I4.b, I4.b0, I4.c
        if ei > ej: return None
        z = min(c.NY(R, y))
        rw = c.del_Ny(R, w)
        need(c.NY(rw, y) == {z}, 'T.a: y should keep its single neighbour')
        t2 = c.del_Nx(rw, z)
        t3 = c.del_Ny(Rw, y)
        tA = c.delete(R, ys=[w, y])
        if dx(z) == 2:
            yp = min(c.NX(g, z) - {y})
            need(c.NX(tA, z) == {yp}, 'T.a2: z should have the single neighbour y prime')
            need(len(c.NY(tA, yp)) == deg(yp) >= 2, 'T.a2: neighbours of y prime')
            t1 = c.del_Ny(tA, yp)
            return 'T.a2', [(-1, t1, (3, 3 + deg(yp), 5)), (-1, t2, (4, 4 + dw, 5)), (+1, t3, (3, 4, 4))]
        return 'T.a3', [(+1, tA, (2, 3, 4)), (-1, t2, (4, 4 + dw, 3 + dx(z))), (+1, t3, (3, 4, 4))]
    d1, d2 = len(c.NY(R, y1)), len(c.NY(R, y2))
    need(d1 >= 1 and d2 >= 1, 'not twin: some d_i = 0')
    if d1 >= 2 and d2 >= 2 and dw == 1: return old_case_terms(g, w, Bset, x, ei, ej)   # I4.b, I4.b0
    if ei > ej: return None
    # the identity (NT): f = f(R - w - y1 - y2) - f(R - w - N[y1] - N[y2]) + f(R - N[w])
    tA = c.delete(R, ys=[w, y1, y2])
    tB = c.del_Ny(c.del_Ny(Rw, y1), y2)
    tC = c.del_Ny(R, w)
    need(c.f_of(g) == c.f_of(tA) - c.f_of(tB) + c.f_of(tC), 'identity (NT)')
    nb = len(c.NY(R, y1) | c.NY(R, y2))
    if d1 >= 2 and d2 >= 2:
        return 'N.c', [(+1, tA, (2, 3, 5)), (-1, tB, (3, 3 + nb, 5)), (+1, tC, (3, 3 + dw, 3))]
    if d1 != 1: y1, y2, d1, d2 = y2, y1, d2, d1
    z = min(c.NY(R, y1))
    need(z not in c.NY(R, w), 'N.a: z adjacent to w')
    need(c.NY(tC, y1) == {z}, 'N.a: y1 should keep its single neighbour')
    t3 = c.del_Nx(tC, z)
    if c.NY(R, y2) == {z}:
        tz = c.del_Nx(Rw, z)
        return 'N.a1', [(-1, tz, (2 if dx(z) == 2 else 3, 4, 3 + dx(z))), (-1, t3, (4, 4 + dw, 3 + dx(z)))]
    return 'N.a2', [(+1, tA, (2, 3, 5)), (-1, tB, (4, 3 + nb, 5)), (-1, t3, (4, 4 + dw, 3 + dx(z)))]

c.case_terms = case_terms

if __name__ == '__main__':
    print('worst-case left-hand sides at the weights, in exact fractions:')
    for lab in sorted(c.WORST):
        if lab == 'I4.a': continue                # not used any more
        v = sum(c.L(*l) for l in c.WORST[lab])
        need(v <= 1, 'inequality %s fails' % lab)
        print('  %-6s %.6f' % (lab, float(v)))
    need(c.A_ >= 1, 'a below 1')
    if sys.argv[1] == 'planted':                  # the random pictures of D12b_leads.py, with longer chains
        import D12b_leads
        c.random_picture = D12b_leads.planted
        sys.argv[1] = 'random'
    c.main()
