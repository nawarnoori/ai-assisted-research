"""The links of Section 13.2 that come from Theorem 1 of Sakuma (1988): each component of a link is replaced by the boundary of a band
with an odd number of half twists. Prints the number of components, the linking number, W(-1), the values V(-1) of the components,
and the first non-zero Milnor numbers (length, number, one example). Needs the program T5_bracket, which verify.py compiles.
usage: python3 J_sakuma.py"""
import S2_links, T5_lib as T


def double(core, half):                 # two parallel strands for each strand; half[r]: extra half twists at the place r
    out = []
    for g in core:
        s = 1 if g > 0 else -1; i = 2 * abs(g); out += [s * i, s * (i - 1), s * (i + 1), s * i]
    for r, h in enumerate(half): out += [(1 if h > 0 else -1) * (2 * r + 1)] * abs(h)
    return out


def jones(d): return T.jones(T.brackets([('x', d)])['x'], T.link_data(d)[1])


def show(name, n, w):
    d = T.braid(n, w); k = S2_links.Link(d); lk = k.lk(); V = jones(d); W = T.W(V, k.mu); knots = [T.at(jones(T.sub(d, (c,))), -1) for c in range(k.mu)]
    print(name, '| components', k.mu, '| linking number', lk[0][1], '| W(-1)', None if W is None else T.at(W, -1), '| knots', *knots, '| Milnor', k.milnor(4, True))
    return V


hopf, whitehead = [1, 1], [1, -2, 1, -2, -2]
show('Whitehead link', 3, whitehead)
v = show('Hopf link, one half twist in each band', 4, double(hopf, (1, 1)))
print('the same Jones polynomial as the link (a):', v == show('link (a)', 3, [2, 1, 1, 2, 2, 1, 1, 2, 1]))
for half in ((1, 1, 0), (0, 1, 1), (-1, -1, 0), (1, 3, 0)): show('Whitehead link, extra half twists %s' % (half,), 6, double(whitehead, half))
