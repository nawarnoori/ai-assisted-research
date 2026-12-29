# Paper A uses this for the comparison of the rule behind test (b) with direct computation (made by a referee). How to run it: see README.md of the paper folder.
"""Referee J: Section 5 (rows, rational tangles) and Table 2, Section 6. Own diagrams, own bracket.
Families T_n are random words in right (H) and bottom (U) twists with the free region at ANY place (more general than the 78)."""
from J_common import *
import random, sys, time
random.seed(20261224)
K = load("J_pd_upto13.txt"); X = load("J_index_map.txt")
Hm = {1: [[{1:1},{}],[{-1:1},{-3:-1}]], -1: [[{-1:1},{}],[{1:1},{3:-1}]]}
Um = {1: [[{3:-1},{1:1}],[{},{-1:1}]], -1: [[{-3:-1},{-1:1}],[{},{1:1}]]}
def vec(M, v): return [add(mul(M[i][0], v[0]), mul(M[i][1], v[1])) for i in (0,1)]
def rowt(r, M): return [add(mul(r[0], M[0][j]), mul(r[1], M[1][j])) for j in (0,1)]
def column(word, v):
    for s, n in word:
        for _ in range(abs(n)): v = vec((Hm if s == 'H' else Um)[1 if n > 0 else -1], v)
    return v
def opened(D, c):
    """brackets P0, P1 of the two smoothings of crossing c, by putting [0] or [inf] there"""
    P0 = bracket(with_tangle(D, c, []))
    b1 = bracket(with_tangle(D, c, [('H', 1)]))                 # = A P0 + A^-1 P1, must be the diagram itself
    return P0, mul({1:1}, add(b1, mul({1:1}, P0), -1)), b1
def scale(p, c, s): return {k+s: c*x for k, x in p.items()}
def single(b): return len(b) == 1
def one_mod(b, p):                                              # +- one power of A modulo p
    b = mod(b, p); return len(b) == 1 and list(b.values())[0] in (1, p-1)
def comps(D): c, w = writhe(D[0]); return c + D[1], w
# ---------- rows
ok = tot = 0
for _ in range(150):
    n = random.choice(list(K)); D = K[n][1]; c = random.randrange(len(D[0]))
    base = comps(D); s0 = None
    # which twist direction is antiparallel: a row of 3 keeps the knot and changes the writhe by 2 more crossings of the sign of c, in both directions;
    # antiparallel rows are those in which smoothing gives the same link: decide by V-formula-free test: orientation of ends
    for side in 'HU':
        D3 = with_tangle(D, c, [(side, 1), (side, 2)] if side == 'H' else [('H', 1), ('U', 0)])
    import itertools
    # arcs of c traversed: compare a->c with b->d using writhe(): positive crossing <=> A-smoothing (H, [0]) is the oriented one
    w0 = comps(D)[1]; Dm = with_tangle(D, c, [('H', -1)]); sign = (w0 - comps(Dm)[1])//2
    # positive: [0] is the oriented smoothing, so twisting on the right is parallel?  oriented arcs of [0]: NW-NE, SW-SE.
    # Right twists join NE, SE of c to the next crossing. Test both directions and keep the one with unchanged writhe slope.
    def rows(j, side):
        k = 2*j-1; k0 = k                                       # k crossings of the kind of c
        if side == 'H': return with_tangle(D, c, [('H', k0)])
        return with_tangle(D, c, [('INF', 0), ('U', k0)])
    V0, V1 = jones(rows(0,'H')), jones(D); S = 2*sign; Dl = add(V1, V0, -1)
    res = {}
    for side in 'HU':
        good = True
        for j in (-3,-2,-1,2,3,4):
            # rows on the bottom start from [inf]: word H^1 then conversion is not available, so build from the crossing itself
            DD = rows(j,'H') if side == 'H' else with_tangle(D, c, [('H', 1), ('U', 2*j-2)]) if j >= 1 else with_tangle(D, c, [('H', -1), ('U', 2*j)])
            g = {S*i: 1 for i in range(j)} if j >= 0 else {S*i: -1 for i in range(j, 0)}
            good &= comps(DD)[0] == 1 and jones(DD) == add(V0, mul(Dl, g))
        res[side] = good
    tot += 1; ok += any(res.values())
print("Proposition 5.1 (rows, j = -3..4) holds in one twist direction for", ok, "of", tot, "random crossings")
# ---------- families
def famcase(D, c, word, pos):
    P0, P1, b1 = opened(D, c); assert b1 == bracket(D)
    side = word[pos][0]; u = column(word[:pos], [ONE, {}])
    r = [P0, P1]
    for s, n in reversed(word[pos+1:]):
        for _ in range(abs(n)): r = rowt(r, (Hm if s == 'H' else Um)[1 if n > 0 else -1])
    M = (Hm if side == 'H' else Um)[1]; mu1, mu2 = ((1,1),(-1,-3)) if side == 'H' else ((-1,3),(1,-1))
    def part(mu, f): Mu = vec(M, u); w = [add(Mu[i], u[i], -mu[0], mu[1]) for i in (0,1)]; return scale(add(mul(r[0], w[0]), mul(r[1], w[1])), *f)
    lead = (1, 3) if side == 'H' else (-1, 1)
    XX = part(mu2, lead); YY = part(mu1, (-lead[0], lead[1]))
    def B(n):
        s = add(scale(XX, mu1[0]**(n % 2), mu1[1]*n), scale(YY, mu2[0]**(n % 2), mu2[1]*n)); q = {}
        while s:                                                # divide by 1 + A^4
            k = min(s); x = s.pop(k); q[k] = x; t = s.get(k+4, 0) - x
            if t: s[k+4] = t
            else: s.pop(k+4, None)
            assert len(q) < 5000
        return q
    return XX, YY, B, (mu1, mu2)
seeds = []
names = sorted(K)
def unknotting(D): return [c for c in range(len(D[0])) if jones(with_tangle(D, c, [('H', -1)])) == ONE]
while len(seeds) < 260:
    n = random.choice(names); D = K[n][1]; c = random.randrange(len(D[0]))
    if len(seeds) % 3 == 0:
        L = unknotting(D)
        if L: c = random.choice(L)
    seeds.append((n, D, c))
for n in ("16nh_0398217","17nh_1956596","17nh_3789658","18nh_04968141","18nh_00720820"):
    for _ in range(12): seeds.append((n, X[n][1], random.randrange(len(X[n][1][0]))))
seeds += [("16nh_0398217", X["16nh_0398217"][1], 5)]*4 + [("18nh_04968141", X["18nh_04968141"][1], 6)]*4 + [("18nh_00720820", X["18nh_00720820"][1], 1)]*4
extra = 0
while extra < 40:                                               # smoothing [0] is an unknot: bottom twists on [0] only add kinks
    n = random.choice(names); D = K[n][1]; c = random.randrange(len(D[0]))
    if single(opened(D, c)[0]) or (extra % 2 and one_mod(opened(D, c)[0], 2)): seeds.insert(0, (n, D, c)); extra += 1
direct = big = allhit = corr = bad = hits = notone = 0; t0 = time.time(); boundmax = 0; dirhit = 0
stat = {}
for i, (n, D, c) in enumerate(seeds):
    k = random.randrange(0, 4); word = []; s = random.choice('HU')
    for _ in range(k+1): word.append((s, random.choice([1,-1,2,-2,3]))); s = 'U' if s == 'H' else 'H'
    pos = random.randrange(len(word))
    if i >= len(seeds)-12: word = [('H',1)]+[('U',1)] if i % 2 else [('H',1)]; pos = len(word)-1
    if i < 40: word = [('U', 1)] + ([('H', random.choice([1,-1]))]*(i % 4 == 3)); pos = 0
    XX, YY, B, mus = famcase(D, c, word, pos)
    for m in (2,3,4,5,6,7):
        e = list(mod(XX, m)) + list(mod(YY, m)); w = max(e)-min(e); N0 = (w+4)//4       # 4|n| > w+4 <=> |n| > N0 or so
        N0 = max(2, next(x for x in range(1000) if 4*(x+1) > w+4)); boundmax = max(boundmax, N0)
        vals = {q: one_mod(B(q), m) for q in range(-N0-15, N0+16)}
        far = [q for q in vals if 4*abs(q) > w+4 and vals[q]]
        if far:
            big += 1
            if not all(vals.values()): bad += 1; print("PROPOSITION 5.3 FAILS", n, c, word, pos, m)
        if m in (5, 7):
            good = []
            for q in vals:
                if vals[q] and not single(B(q)):
                    DD = with_tangle(D, c, word[:pos]+[(word[pos][0], q)]+word[pos+1:]); C, wr = comps(DD)
                    if C == 1:
                        v = from_bracket(B(q), wr)
                        if mod(v, m) == ONE and v != ONE: good.append(q); assert jones(DD) == v
                        elif mod(v, m) != ONE: notone += 1
            stat[m] = stat.get(m, 0) + len(good); corr += bool(good)
            if good and min(map(abs, good)) > N0: bad += 1; print("COROLLARY 5.4 FAILS", n, c, word, pos, m)
    # direct diagrams at the bound, beyond it, and at random n
    for q in (N0+1, -(N0+1), N0+6, -(N0+6), random.randrange(-N0, N0+1)):
        DD = with_tangle(D, c, word[:pos]+[(word[pos][0], q)]+word[pos+1:]); direct += 1
        if bracket(DD) != B(q): bad += 1; print("DIRECT BRACKET DIFFERS", n, c, word, pos, q)
print(len(seeds), "random (knot, crossing, family) cases;", direct, "diagrams with |n| up to", boundmax+6, "drawn and computed directly; failures of any kind:", bad)
print("cases (with modulus 2..7) in which some n beyond the bound gives a power of A:", big, "- there every n gives one")
print("knots with V = 1 modulo p, V != 1 found, by p:", stat, "; (family, p) with such a knot:", corr, "; powers t^k, k != 0:", notone, "; seconds", round(time.time()-t0))
# ---------- 78 families contain every rational tangle with at most 5 crossings
from fractions import Fraction
def frac(word, n=None):                                         # p/q as a pair, [0] = 0/1; right: x+1; bottom: 1/(1+1/x)
    p, q = 0, 1
    for s, k in word:
        if s == 'H': p += k*q
        else: q += k*p
    if q < 0 or (q == 0 and p < 0): p, q = -p, -q
    return p, q
need = set()
def cf(w, tot):
    need.add(frac(w))
    if tot < 5:
        for s in 'HU':
            for sg in (1,-1): cf(w+[(s, sg)], tot+1)
cf([], 0)
def allwords(maxc):                                              # words written without the free region
    out = [[]]; layer = [[]]
    for _ in range(maxc):
        layer = [w+[(s, g)] for w in layer for s in 'HU' for g in (1,-1)]; out += layer
    return out
got = set()
for line in open("../../knot-tables/tangle-all/families_4.txt"):
    f = line.rstrip().split(";"); toks = f[3].split()
    for n in range(-6, 7):                                       # words start from [0] if the first letter is h, from [inf] if v
        p, q = (0, 1) if toks[0][0] == 'h' else (1, 0)
        for tk in toks:
            k = n if tk[1:] == "*" else int(tk[1:])
            if tk[0] == 'h': p += k*q
            else: q += k*p
        if q < 0 or (q == 0 and p < 0): p, q = -p, -q
        got.add((p, q))
print("rational tangles with at most 5 crossings:", len(need), "; missing from the 78 families:", len(need-got))
