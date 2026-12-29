"""Checks of Theorems 3 to 6, Lemmas 9.2, 10.1, 11.1 and Proposition 12.1 of paper H, version m, with whole polynomials.
usage: python3 G_check.py part seed      (parts: two, three, sublinks, examples, pretzel, words)
Needs the compiled program T5_bracket. Every part prints lines 'ok ...' or 'FAILURE ...' and a count of the links that it tested.
The Conway polynomial of a closed braid is computed from the reduced Burau matrix, so its sign is fixed and it does not use the Jones polynomial."""
import collections, itertools, random, sys
from fractions import Fraction
sys.dont_write_bytecode = True
from T5_lib import *
from math import prod
part, seed = sys.argv[1], int(sys.argv[2]); rnd = random.Random(seed); count = collections.Counter(); failed = 0


def check(ok, what):
    global failed
    count[what] += 1
    if not ok: failed += 1; print('FAILURE', what)
    return ok


# Laurent polynomials in t: dictionaries exponent -> coefficient
def add(p, q, c=1):
    r = dict(p)
    for e, x in q.items():
        r[e] = r.get(e, 0) + c * x
        if not r[e]: del r[e]
    return r
def mul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items(): r[a + b] = r.get(a + b, 0) + x * y
    return {e: x for e, x in r.items() if x}
def shift(p, k): return {e + k: x for e, x in p.items()}
def value(p, t): return sum(x * t ** (e % 2) for e, x in p.items())                       # t = 1 or -1
U, F6 = {1: 1, 0: -1}, mul({2: 1, 1: 1, 0: 1}, {2: 1, 0: 1})
def over(p, q): return {} if not p else divide(p, q)
def factor(p, n):                                    # p / ((t-1)^n (t^2+t+1)(t^2+1)), or None
    for q in [U] * n + [F6]:
        p = over(p, q)
        if p is None: return None
    return p
def order(p):                                        # order at t = 1
    k = 0
    while p:
        q = divide(p, U)
        if q is None: return k
        p, k = q, k + 1
    return 10 ** 9
def in_t(W): assert all(e % 2 == 0 for e in W); return {e // 2: x for e, x in W.items()}


def data(evs):
    """for every diagram a dictionary: set of components -> (V in s, W in t or None)"""
    items, meta, out = [], {}, [{} for _ in evs]
    for n, ev in enumerate(evs):
        c = trace(ev)[0]
        for r in range(1, c + 1):
            for S in itertools.combinations(range(c), r):
                e = ev if r == c else sub(ev, S); name = '%d_%s' % (n, '.'.join(map(str, S)))
                items.append((name, e)); meta[name] = (n, S, link_data(e)[1])
    b = brackets(items)
    for name, (n, S, w) in meta.items():
        V = jones(b[name], w); X = W(V, len(S)); out[n][S] = (V, None if X is None else in_t(X))
    return out


# the Conway polynomial of a closed braid, with its sign
def conway(n, w):
    """coefficients a_0, a_1, ... of the closure of the braid word w on n strands"""
    if n == 1: return [1] + [0] * 6
    one = [[{0: 1} if i == j else {} for j in range(n - 1)] for i in range(n - 1)]; M = [r[:] for r in one]
    for g in w:
        i = abs(g) - 1; B = [r[:] for r in one]
        if g > 0:
            B[i][i] = {1: -1}
            if i: B[i][i - 1] = {1: 1}
            if i < n - 2: B[i][i + 1] = {0: 1}
        else:
            B[i][i] = {-1: -1}
            if i: B[i][i - 1] = {0: 1}
            if i < n - 2: B[i][i + 1] = {-1: 1}
        new = []
        for r in M:
            row = []
            for j in range(n - 1):
                z = {}
                for k in range(n - 1): z = add(z, mul(r[k], B[k][j]))
                row.append(z)
            new.append(row)
        M = new
    M = [[add(one[i][j], M[i][j], -1) for j in range(n - 1)] for i in range(n - 1)]
    def det(rows):
        if not rows: return {0: 1}
        z = {}
        for j in range(len(rows)):
            if rows[0][j]: z = add(z, mul(rows[0][j], det([r[:j] + r[j + 1:] for r in rows[1:]])), (-1) ** j)
        return z
    d = over(det(M), {i: 1 for i in range(n)}); assert d is not None
    e = sum(1 if g > 0 else -1 for g in w) - n + 1; p = {2 * k - e: x * (-1) ** (e % 2) for k, x in d.items()}; a = {}
    while p:                                         # p is a polynomial in z = s - 1/s
        h = max(p); a[h] = p[h]; assert h >= 0; z = {0: 1}
        for _ in range(h): z = mul(z, {1: 1, -1: -1})
        p = add(p, z, -a[h])
    return [a.get(k, 0) for k in range(max(list(a) + [6]) + 1)]


def closed(n, w): return trace(braid(n, w))[0]
def part_of(n, w, keep):                             # the braid of the strands whose component lies in keep
    label = list(range(n))
    for g in w: i = abs(g) - 1; label[i], label[i + 1] = label[i + 1], label[i]
    group = {}                                       # cycles of the permutation, numbered as in T5_lib: by their first strand
    k = 0
    for s in range(n):
        if s in group: continue
        x = s
        while x not in group: group[x] = k; x = label[x]
        k += 1
    cur, out = [group[s] in keep for s in range(n)], []
    for g in w:
        i = abs(g) - 1
        if cur[i] and cur[i + 1]: out.append((1 if g > 0 else -1) * (sum(cur[:i]) + 1))
        cur[i], cur[i + 1] = cur[i + 1], cur[i]
    return sum(cur), out


def word(n, k): return [rnd.choice((1, -1)) * rnd.randint(1, n - 1) for _ in range(k)]
def det_zero(n, w):                                  # V(-1) = 0 for the closure, from the Conway polynomial at 2i
    a = conway(n, w); return sum(a[k] * (-4) ** (k // 2) for k in range(1, len(a), 2)) == 0


def theorem5(n, w, r):
    """Lemma 11.1 for every link with two components, Theorem 5 if V(-1) = 0"""
    ev = braid(n, w); l = link_data(ev)[2][0][1]; a = conway(n, w); a2 = sum(conway(*part_of(n, w, {j}))[2] for j in (0, 1)); lam = a[3] - l * a2
    check(a[0] == 0 and a[1] == l, 'the coefficient a_1 is the linking number')
    V, X = r[(0, 1)]; K = mul(r[(0,)][1], r[(1,)][1]); sV = {e + 1: -x for e, x in V.items()}; N = in_t(sV)
    # Lemma 11.1, multiplied by 1 + t: compare the first four coefficients at t = 1, with the binomial series for t^(3l/2)
    def taylor(p): return [sum(x * prod(e - j for j in range(k)) for e, x in p.items()) // [1, 1, 2, 6][k] for k in range(4)]
    b = [Fraction(1)]
    for k in range(3): b.append(b[-1] * (Fraction(3 * l, 2) - k) / (k + 1))
    kk = taylor(K); s = [sum(b[i] * kk[k - i] for i in range(k + 1)) for k in range(4)]; nn = taylor(N); d = [nn[k] - 2 * s[k] - (s[k - 1] if k else 0) for k in range(4)]
    L = Fraction(l); c2, c3 = 3 * L * L / 8, Fraction(3, 2) * lam + L / 8 - 3 * L * L / 8 + 7 * L ** 3 / 16
    check(d == [0, 0, 2 * c2, 2 * c3 + c2], 'Lemma 11.1')
    if l: count['Lemma 11.1, linking number not 0'] += 1
    if X is None: check(not det_zero(n, w), 'W is a Laurent polynomial exactly if V(-1) = 0'); return None
    check(det_zero(n, w), 'W is a Laurent polynomial exactly if V(-1) = 0')
    k = l // 4; check(l % 4 == 0 and (lam - k) % 4 == 0, 'Theorem 5: 4 divides l and lambda - k')
    Q = factor(add(X, shift(K, 6 * k), -1), 2); check(Q is not None and value(Q, 1) == k * k, 'Theorem 5: the factorisation, Q(1) = k^2')
    diff = value(X, -1) - value(K, -1); check((diff - 4 * (lam - k) - 8 * k * k) % 32 == 0, 'Theorem 5: the congruence')
    check((diff - 8 * k * k) % 16 == 0, 'Remark 11.2')
    count['l = %d, difference %d modulo 32' % (l, diff % 32)] += 1
    if l == 0:
        Q = factor(add(X, K, -1), 3); check(Q is not None and 4 * value(Q, 1) == a[3], 'Theorem 5, l = 0: Q_0(1) = a_3/4')
        count['a_3/4 odd'] += a[3] % 8 == 4
    return l, lam, diff


def subsets(S): return [T for r in range(len(S) + 1) for T in itertools.combinations(S, r)]
def alternating(r, S):                               # Y_S and Y'_S
    Y = {}; Z = {0: 1}
    for T in subsets(S): Y = add(Y, r[T][1] if T else {0: 1}, (-1) ** (len(S) - len(T)))
    for i in S: Z = mul(Z, add(r[(i,)][1], {0: -1}))
    return Y, Z


if part == 'two':
    links = []
    tok = [[1], [-1], [2], [-2], [1, 1], [2, 2], [-1, -1], [2, 1, 1, 2], [-2, -1, -1, -2]]
    while len(links) < 500:                          # closed braids with V(-1) = 0 and any linking number
        n = rnd.choice((3, 3, 4)); w = sum((rnd.choice(tok) for _ in range(rnd.randint(3, 8))), []) if n == 3 else word(4, rnd.randint(6, 14))
        if len(w) <= 24 and closed(n, w) == 2 and det_zero(n, w): links.append((n, w))
    while len(links) < 700:                          # closed braids without this condition, for Lemma 11.1
        n = rnd.choice((2, 3, 4)); w = word(n, rnd.randint(2, 12))
        if closed(n, w) == 2: links.append((n, w))
    for j in (1, 2, 3, 4, 6, -2, -4, -6):            # one strand led j times around two others
        for m in (1, 3, -1, -3): links.append((3, [(1 if j > 0 else -1) * g for g in (2, 1, 1, 2)] * abs(j) + [1 if m > 0 else -1] * abs(m)))
    b = [1, -3, -2, 3, 1, -2, -3, 1, 2, 2]; links += [(4, b), (4, [-g for g in b])]
    for i in range(0, len(links), 100):
        for (n, w), r in zip(links[i:i + 100], data([braid(n, w) for n, w in links[i:i + 100]])): theorem5(n, w, r)
    check(any(k.startswith('l = 8, difference 16') for k in count) and count['a_3/4 odd'] > 0, 'the sample contains l = 8 and an odd a_3/4')

if part == 'three':                                  # Theorem 6: linking numbers 0 and W a Laurent polynomial; (M) is not assumed
    two, links = [[1, -3, -2, 3, 1, -2, -3, 1, 2, 2]], []
    two.append([-g for g in two[0]])
    while len(two) < 14:
        w = word(4, rnd.randint(8, 13)); ev = braid(4, w)
        if closed(4, w) == 2 and link_data(ev)[2][0][1] == 0 and det_zero(4, w) and conway(4, w)[3]: two.append(w)
    for w in two[:2]:                                # split union with a trivial knot
        links.append((5, w))
    for _ in range(40):                              # sums of two such links along a component
        a, b = rnd.choice(two), rnd.choice(two); links.append((7, a + [(abs(g) + 3) * (1 if g > 0 else -1) for g in b]))
    while len(links) < 700:
        n = rnd.choice((3, 4, 4, 5)); w = word(n, rnd.randint(6, 14)); ev = braid(n, w); c, _, lk = link_data(ev)
        if c == 3 and not any(lk[i][j] for i in range(3) for j in range(i)): links.append((n, w))
    for i in range(0, len(links), 50):
        for (n, w), r in zip(links[i:i + 50], data([braid(n, w) for n, w in links[i:i + 50]])):
            full = max(r, key=len); c = len(full)
            if any(link_data(braid(n, w))[2][i][j] for i in range(c) for j in range(i)): continue
            if c != 3 or r[full][1] is None: count['not used: W is not a Laurent polynomial'] += 1; continue
            K = {0: 1}
            for i in full: K = mul(K, r[(i,)][1])
            total = sum(conway(*part_of(n, w, set(p)))[3] for p in itertools.combinations(full, 2)); Q = factor(add(r[full][1], K, -1), 3)
            check(Q is not None and 4 * value(Q, 1) == total, 'Theorem 6: the factorisation, Q(1) = (sum of the a_3)/4')
            check((value(r[full][1], -1) - value(K, -1) - 4 * total) % 32 == 0, 'Theorem 6: the congruence')
            count['sum of the a_3 is %d' % total] += 1
            if all(r[S][1] is not None for S in subsets(full) if S):
                Y, _ = alternating(r, full); check(order(Y) >= 4, 'Lemma 9.2(a) for |S| = 3')
    check(sum(v for k, v in count.items() if k.startswith('sum of') and k != 'sum of the a_3 is 0') > 20, 'the sample contains sums that are not 0')

if part == 'sublinks':                               # Theorems 3 and 4 and the divisibility of Phi_S, on the families of T5_test.py with (M)
    source = open(HERE + '/T5_test.py').read().split('cnt=collections.Counter()')[0]; argv = sys.argv
    for fam, number in (('rib2', 60), ('wh2', 60), ('bdry', 30), ('rib3', 80), ('wh3', 80), ('inf3', 40), ('rib4', 25)):
        sys.argv = ['x', fam, '0', str(seed)]; g = {}; exec(source, g); evs = [g['gen']() for _ in range(number)]
        for i in range(0, number, 20):
            for r in data(evs[i:i + 20]):
                full = max(r, key=len); count['links'] += 1; pairs = 0
                if not check(all(x[1] is not None for x in r.values()), 'Theorem 1: W is a Laurent polynomial for all sublinks'): continue
                for S in subsets(full):
                    if len(S) < 2: continue
                    Y, Z = alternating(r, S); check(order(Y) >= 2 * len(S), 'Lemma 9.2(b)'); P = add(Y, Z, -1)
                    check(factor(P, 2 * len(S)) is not None, 'proof of Theorem 4: (t-1)^(2|S|)(t^2+t+1)(t^2+1) divides Phi_S')
                    if len(S) == 2: pairs += value(P, -1)
                K = {0: 1}
                for i in full: K = mul(K, r[(i,)][1])
                d = value(r[full][1], -1) - value(K, -1); check(factor(add(r[full][1], K, -1), 4) is not None and d % 32 == 0, 'Theorem 3')
                check((d - pairs) % 128 == 0, 'Theorem 4 modulo 128')
                count['the two sides of Theorem 4 differ'] += d != pairs; count['they differ modulo 256'] += (d - pairs) % 256 != 0

if part == 'examples':
    def parallels(n, w, m):                          # m parallels with framing 0
        ev = braid(n, w); wr = link_data(ev)[1]; c = cable(ev, [m]); return c[:n * m] + (fulltwist(m, 0, -wr) if wr else []) + c[n * m:]
    for name, n, w, one, two, three in (('figure-eight knot', 3, [1, -2, 1, -2], 5, 25, 509), ('trefoil', 2, [1, 1, 1], -3, -23, 261)):
        ev = parallels(n, w, 3); r = data([ev])[0]; v = {S: value(r[S][1], -1) for S in r}; lk = link_data(ev)[2]
        check(all(lk[i][j] == 0 for i in range(3) for j in range(i)) and all(v[S] == {1: one, 2: two, 3: three}[len(S)] for S in v), 'three parallels of the %s: %d, %d, %d' % (name, one, two, three))
        check(three - one ** 3 - 3 * (two - one ** 2) == 384, 'the two sides of Theorem 4 differ by 384 = 3 * 128 (%s)' % name)
    w = [2, 1, 1, 2] * 4 + [1]; r = data([braid(3, w)])[0]; l, lam, d = theorem5(3, w, r)
    check((l, d) == (8, 16) and value(r[(0, 1)][1], -1) == 17 and value(r[(0,)][1], -1) == value(r[(1,)][1], -1) == 1, 'the closure of (s2 s1^2 s2)^4 s1: l = 8, W(-1) = 17')

if part == 'pretzel':                                # Proposition 12.1, with Delta from the formula for Seifert manifolds, and P(-6,10,15)
    import contextlib, io
    import M1_check as M, S2_links
    with contextlib.redirect_stdout(io.StringIO()): import T5_montesinos as X
    chosen = [(p, e) for p, e in X.good if sum(map(abs, p)) <= 34]; special = tuple(sorted((-6, 10, 15)))
    if special not in [p for p, _ in chosen]: chosen.append((special, X.pretzel(special)))
    for (p, ev), r in zip(chosen, data([e for _, e in chosen])):
        l = link_data(ev)[2][0][1]; a = M.conway(ev); k = l // 4; check(l % 4 == 0 and abs(a[0]) == abs(l), 'pretzel links: 4 divides l')
        a2 = 0                                       # V_K(-1) = 1 - 4a_2 + 16a_4 - ... does not give a_2; V''_K(1) = -6a_2 does
        for j in (0, 1): a2 += -sum(x * e * (e - 1) for e, x in r[(j,)][1].items()) // 6
        W1, v = r[(0, 1)][1], mul(r[(0,)][1], r[(1,)][1]); D = X.delta(p); h = (len(D) - 1) // 2
        d1, di = sum(D), sum(c * (1, 0, -1, 0)[(j - h) % 4] for j, c in enumerate(D)); ok = False
        for sign in ((1, -1) if l == 0 else (1 if a[0] == l else -1,)):
            lam = sign * a[1] - l * a2; rhs = lam - k + 2 * k * k
            Q = factor(add(W1, shift(v, 6 * k), -1), 2)
            if Q is None or value(Q, 1) != k * k or (value(W1, -1) - value(v, -1) - 4 * (lam - k) - 8 * k * k) % 32: continue
            ok |= (lam - k) % 4 == 0 and ((d1 - di - rhs) % 8 == 0 or (d1 - di + rhs) % 8 == 0)
        check(ok, 'Theorem 5 and Proposition 12.1 on pretzel links'); count['pretzel links with l = %d' % abs(l)] += 1
        if p == special: check((abs(l), value(W1, -1), sorted(value(r[(j,)][1], -1) for j in (0, 1))) == (8, -431, [-15, 1]) and (-431 + 15) % 32 == 0, 'P(-6,10,15): l = 8 up to sign, components -15 and 1, W(-1) = -431')

if part == 'words':                                  # the words printed in Section 8 are the diagrams of S2_refute.links
    import re
    links = {l.split()[0].replace('_author_letters_+-', ''): l.split()[1:] for l in open(HERE + '/S2_refute.links')}
    text = open(HERE + '/../sections/08-counterexamples.tex').read(); found = re.findall(r'\\item \\texttt\{(\w+)\}: \{\\footnotesize\\ttfamily (.*?)\\par\}', text)
    check(len(found) == 5, 'five printed words')
    for name, w in found: check(''.join(w.replace('{-}', '-').split()) == ''.join(links[name]), 'the printed word of ' + name)

    # the bands: the fused links without their bands
    w = {name: text.replace('{-}', '-').split() for name, text in found}
    def comps(z): return trace([(x[0], int(x[1:])) for x in z])[0]
    def without(z, *places): return [x for i, x in enumerate(z) if i not in {j for p in places for j in (p, p + 1)}]
    a = w['fuse3Wh10']; i = [j for j in range(len(a) - 3) if a[j:j + 4] == ['n3', 'n1', 'u1', 'u3']]
    check(len(i) == 1 and without(a, i[0] + 1) == w['BDwhitehead'] and (comps(w['BDwhitehead']), comps(a)) == (4, 3), 'fuse3Wh10 without n1 u1 is the word of BDwhitehead; components 4 and 3')
    a = w['fuse3Bor46']; i = [j for j in range(2, len(a) - 1) if a[j - 1:j + 2] == ['-7', 'n3', 'u3'] or a[j:j + 2] == ['n9', 'u9'] or a[j - 2:j + 2] == ['+2', '+0', 'n3', 'u3']]
    b = without(a, *i); j = b.index('-7'); check(len(i) == 3 and b[j - 1:j + 3] == ['+0', '-7', '+7', '-0'] and b[:j - 1] + b[j + 3:] == w['BDbor'] and (comps(w['BDbor']), comps(a)) == (6, 3), 'fuse3Bor46 without its three bands is the word of BDbor; components 6 and 3')
    a = w['f294']; cups, caps = ['u%d' % i for i in range(6)], ['n%d' % i for i in reversed(range(6))]
    def clasp_word(i, e): return ['u%d' % i, '%s%d' % (e, i - 1), '%s%d' % (e, i + 1), 'n%d' % i]
    def normal(z):                                   # +2 +0 is written +0 +2, and -4 -2 is written -2 -4; these crossings commute
        z = z[:]
        for j in range(len(z) - 1):
            if z[j:j + 2] in (['+2', '+0'], ['-4', '-2']): z[j:j + 2] = [z[j + 1], z[j]]
        return z
    beta = a[6:30]; C = [clasp_word(i, e) for i in (1, 3, 5) for e in '+-']
    ok = a == cups + beta + sum(C, []) + ['-3', '-1'] + caps
    b = w['BDbor']; ok &= b == ['u0', 'u1'] + C[0] + C[1] + ['u2', 'u3'] + C[2] + C[3] + ['u4', 'u5'] + C[5] + C[4] + b[-30:-6] + caps and normal(b[-30:-6]) == normal(beta)
    two = [1, -2] * 3; doubled = []                  # the 2-parallel of the pure braid (s1 s2^-1)^3
    for g in two: p = 2 * abs(g) - 1; doubled += ['%s%d' % ('+' if g > 0 else '-', q) for q in (p, p - 1, p + 1, p)]
    ok &= normal(beta) == normal(doubled); check(ok and comps(a) == 4, 'f294: the two crossings, the clasps and the 2-parallel of the braid are as stated in Section 8; components 6 and 4')

for k in sorted(count): print('   %6d  %s' % (count[k], k))
print('%s: %s' % (part, 'no failure' if not failed else '%d FAILURES' % failed))
sys.exit(bool(failed))
