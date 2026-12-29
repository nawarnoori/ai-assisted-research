# Used for: Theorem thm:better and Appendix sec:cases.
# Build and run: see README.md of the folder code.
"""D12b: numbers for sections 9 to 12 of D12-two-step-bound.md (the three leads).

Part 1 (random pictures, seed and count on the command line):
  - the identity (NT) for a pair of leaves whose chain ends have paths {w, y1} and {w, y2}, y1 != y2:
        f(G) = f(R - w - y1 - y2) - f(R - w - N[y1] - N[y2]) + f(R - N[w]),
    and the twin form f(G) = f(R - w - y) + f(R - w - N[y]) + f(R - N[w]);
  - how often the two tight configurations occur with exact losses and with both terms reduced
    and connected (so that nothing local forces a gain): Step II (case S1) and type B with both
    chain ends of degree 4 (case I3 with k1 = k2 = 3).
Part 2: the walls of the scheme, by bisection, and the best rate of the list of cases of Theorem A'.
Run: python3 D12b_leads.py SEED COUNT
"""
import sys, random
import D12_check as c

def tight_checks(n, te, he, out):
    g = c.graph_of(n, te, he)
    if not (c.is_reduced(g) and c.connected(g)) or c.sizes(g) == (1, 1): return
    r = c.rank(g); nx, ny = c.sizes(g)
    deg = lambda y: len(c.NY(g, y)); dx = lambda v: len(c.NX(g, v))
    for cc, w, lv in c.clusters(n, te, he):
        inside = set(lv) | {cc}
        B = {j for j, (p, q) in enumerate(he) if p in inside and q in inside}
        for x in B:
            e1, e2 = sorted(c.NX(g, x))
            for (ei, ej) in ((e1, e2), (e2, e1)):
                # ---- Step II, tight form
                if deg(ei) == 3 and deg(ej) == 3 and w is not None and c.NY(g, ei) & B == {x} and c.NY(g, ej) & B == {x}:
                    out['S1 pairs with two more edges at each leaf'] += 1
                    ta = c.delete(c.del_Ny(g, ej), ys=[w]); tb = c.del_Ny(c.delete(g, ys=[ej]), ei)
                    exact = all(c.rank(t) == r - 1 and c.sizes(t) == (nx - 3, ny - 2) for t in (ta, tb))
                    if exact:
                        out['... with exact losses (1;3;2) in both terms'] += 1
                        if all(c.is_reduced(t) and c.connected(t) for t in (ta, tb)):
                            out['... and both terms reduced and connected'] += 1
                            if out['S1 example'] is None or len(te) < len(out['S1 example'][1]):
                                out['S1 example'] = (n, te, he, x)
                # ---- type B
                if deg(ei) == 2 and deg(ej) == 2:
                    u1 = min(c.NY(g, ei) - {x}); u2 = min(c.NY(g, ej) - {x})
                    if dx(u1) < 3 or dx(u2) < 3: continue
                    P1 = c.NX(g, u1) - {ei}; P2 = c.NX(g, u2) - {ej}
                    R = c.delete(g, xs=[x, u1, u2], ys=[ei, ej])
                    if len(P1) == 2 and len(P2) == 2 and ei < ej:
                        y1 = min(P1 - {w}); y2 = min(P2 - {w})
                        if y1 != y2:
                            lhs = c.f_of(g)
                            rhs = (c.f_of(c.delete(R, ys=[w, y1, y2]))
                                   - c.f_of(c.del_Ny(c.del_Ny(c.delete(R, ys=[w]), y1), y2))
                                   + c.f_of(c.del_Ny(R, w)))
                            assert lhs == rhs, 'identity (NT) fails'
                            out['identity (NT) checked'] += 1
                        else:
                            lhs = c.f_of(g)
                            rhs = (c.f_of(c.delete(R, ys=[w, y1])) + c.f_of(c.del_Ny(c.delete(R, ys=[w]), y1))
                                   + c.f_of(c.del_Ny(R, w)))
                            assert lhs == rhs, 'twin identity fails'
                            out['twin identity checked'] += 1
                    if len(P1) == 3 and len(P2) == 3:
                        out['type B, both chain ends of degree 4 (counted from each end)'] += 1
                        t1 = c.del_Ny(c.del_Nx(g, u1), ej); t2 = c.del_Nx(c.delete(g, xs=[u1]), x)
                        # the two-term identity through x
                        assert c.f_of(g) == c.f_of(c.delete(R, ys=P1 | P2)) - c.f_of(c.del_Nx(g, x))
                        if c.rank(t1) == r - 2 and c.rank(t2) == r - 1:
                            out['... with exact losses (2;3;5) and (1;2;2)'] += 1
                            if c.is_reduced(t2) and c.connected(t2):
                                out['... and the second term reduced and connected'] += 1
                                if c.is_reduced(t1) and c.connected(t1):
                                    out['... and the first term reduced and connected as well'] += 1
                                    if out['I3 example'] is None or len(te) < len(out['I3 example'][1]):
                                        out['I3 example'] = (n, te, he, x)
                        if ei < ej:
                            # the same from both ends at once, first without looking at the ranks
                            s1 = c.del_Ny(c.del_Nx(g, u2), ei); s2 = c.del_Nx(c.delete(g, xs=[u2]), x)
                            if all(c.is_reduced(t) and c.connected(t) for t in (t1, t2, s1, s2)):
                                out['type B, degree 4 at both ends, all four terms reduced and connected'] += 1
                                if out['I3 counting example'] is None or len(te) < len(out['I3 counting example'][1]):
                                    out['I3 counting example'] = (n, te, he, x)
                                if (c.rank(t1), c.rank(t2), c.rank(s1), c.rank(s2)) == (r - 2, r - 1, r - 2, r - 1):
                                    out['... and the rank losses exact from both ends'] += 1
                                    if out['I3 exact example'] is None or len(te) < len(out['I3 exact example'][1]):
                                        out['I3 exact example'] = (n, te, he, x)

def planted(rng):
    """Random picture with pairs of leaves planted; chain ends reach further than in D12_check."""
    n = rng.randint(4, 9)
    te = c.random_tree(n, rng)
    he = []
    for _ in range(rng.randint(0, 2 * n)):
        a, b = rng.sample(range(n), 2); he.append((a, b))
    for _ in range(rng.choice([1, 1, 2, 2, 3])):
        cc = rng.randrange(n); p, q = n, n + 1
        te += [(p, cc), (q, cc)]; n += 2
        he += [(p, q)]
        for leaf in (p, q):
            for _ in range(rng.choice([1, 1, 2])):
                he.append((leaf, rng.randrange(n - 2)))
    return n, te, he

def bisect(ok, lo=0.55, hi=0.65):
    for _ in range(60):
        mid = (lo + hi) / 2
        if ok(mid): lo = mid
        else: hi = mid
    return lo

def walls():
    print('\nWalls of the scheme (b = 2t from (S1); a = 1/(t b^2 g^2) must be at least 1):')
    # type B closed by g alone when both chain ends have at least m+1 neighbours: loss (2;3;m+2)
    for m in (3, 4, 5, 6):
        def ok(t):
            g = max(1.0, (2 * t**3 / (1 - t)) ** (1.0 / (m - 2)))
            return t < 1 and t * (2*t)**2 * g**2 <= 1 and t * t * g + t <= 1
        t = bisect(ok)
        print('  type B needs g only from path length %d on: largest t = %.5f, rate %.5f, g = %.5f'
              % (m, t, 1/t, max(1.0, (2 * t**3 / (1 - t)) ** (1.0 / (m - 2)))))
    # the first wall in closed form: u = b g, u^7 (u^2 - 1) = 4
    u = bisect(lambda v: v**7 * (v*v - 1) <= 4, 1.2, 1.4)
    print('  first wall: u^7 (u^2 - 1) = 4 at u = %.6f, rate u^2 = %.6f' % (u, u*u))
    # Step II relaxed: 2 t (1 - d) / b <= 1 for a forced gain of the fraction d on the sum of the two terms
    for d in (0.01, 0.02, 0.05, 0.10):
        def ok(t):
            b = 2 * t * (1 - d); g = max(1.0, t * t * b / (1 - t))
            return t * b * b * g * g <= 1 and t * t * g + t <= 1
        t = bisect(ok)
        print('  if the tight Step II had factor %.2f: largest t = %.5f, rate %.5f' % (1 - d, t, 1/t))
    for d in (0.01, 0.02, 0.05):
        def ok(t):
            b = 2 * t
            if 1 / (1 - d) - t <= 0: return False
            g = max(1.0, t * t * b / (1 / (1 - d) - t))
            return t * b * b * g * g <= 1 and t * t * g + t <= 1
        t = bisect(ok)
        print('  if the tight type B had factor %.2f: largest t = %.5f, rate %.5f' % (1 - d, t, 1/t))

def refined22():
    """Largest t for the list of cases of Theorem A' (section 10)."""
    L = lambda t, b, g, i, j, k: t**i * b**(2*i-j) * g**(2*i-k)
    def lhs(t, b, g):
        l = lambda i, j, k: L(t, b, g, i, j, k)
        return {
            'S1': 2*l(1,3,2), 'S2': l(1,3,1)+l(2,4,3), 'I1': l(2,4,3)+l(1,2,2), 'I2': 2*l(2,3,3),
            'I3': l(2,3,5)+l(1,2,2), 'I4.0': 2*l(2,3,4),
            'I4.b': l(2,3,4)+l(4,6,5)+l(3,4,4), 'I4.c': l(2,3,4)+l(3,5,3)+l(3,5,4),
            'T.a2': l(3,5,5)+l(4,5,5)+l(3,4,4), 'T.a3': l(2,3,4)+l(4,5,6)+l(3,4,4),
            'N.a1': l(2,4,5)+l(4,5,5), 'N.a2': l(2,3,5)+2*l(4,5,5), 'N.c': l(2,3,5)+l(3,5,5)+l(3,5,3),
            'a >= 1': t*b*b*g*g}
    def ok(t):
        b = 2*t
        for n in range(0, 3001):
            g = 1 + n * 0.00005
            if all(v <= 1 + 1e-12 for v in lhs(t, b, g).values()): return True
        return False
    t = bisect(ok)
    b = 2*t
    g = next(1 + n*0.00005 for n in range(3001) if all(v <= 1 + 1e-9 for v in lhs(t, b, 1 + n*0.00005).values()))
    print("\nThe list of cases of Theorem A' (section 10), b = 2t, g on a grid of step 0.00005:")
    print('  largest t = %.5f, rate %.5f, b = %.5f, g = %.5f' % (t, 1/t, b, g))
    for k, v in lhs(t, b, g).items(): print('    %-8s %.5f' % (k, v))

if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    keys = ['S1 pairs with two more edges at each leaf', '... with exact losses (1;3;2) in both terms',
            '... and both terms reduced and connected',
            'type B, both chain ends of degree 4 (counted from each end)', '... with exact losses (2;3;5) and (1;2;2)',
            '... and the second term reduced and connected', '... and the first term reduced and connected as well',
            'type B, degree 4 at both ends, all four terms reduced and connected',
            '... and the rank losses exact from both ends',
            'identity (NT) checked', 'twin identity checked']
    out = {k: 0 for k in keys}
    examples = ('S1 example', 'I3 example', 'I3 counting example', 'I3 exact example')
    for k in examples: out[k] = None
    made = 0
    while made < count:
        pic = planted(rng)
        if len(pic[1]) > 16: continue
        red = c.reduce_picture(*pic)
        if red is None: continue
        g = c.graph_of(*red)
        if not g[0] or not c.connected(g): continue
        tight_checks(*red, out)
        made += 1
        if c._f.cache_info().currsize > 300000: c._f.cache_clear()
    print('seed %d, %d reduced connected pictures' % (seed, made))
    for k in keys: print('  %-72s %d' % (k, out[k]))
    for k in examples:
        if out[k]:
            n, te, he, x = out[k]
            g = c.graph_of(n, te, he)
            print('  %s: %d points, tree edges %s, edges of H %s, x = edge number %d, f = %d, rank %d'
                  % (k, n, te, he, x, c.f_of(g), c.rank(g)))
    walls()
    refined22()
