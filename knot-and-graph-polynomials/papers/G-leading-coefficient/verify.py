#!/usr/bin/env python3
"""Quick numerical checks of the theorems of paper G. usage: python3 verify.py [seed]
Needs Python 3 and g++ (one program is compiled in the folder programs and removed again).
The program prints PASS or FAIL for each check. All values of c_j are compared modulo the prime 2147483629.
The polynomial V_L is computed from planar matchings (programs/K2_jones.cpp), not from the formulas of the paper."""
import os, random, subprocess, sys, time
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
HERE = os.path.dirname(os.path.abspath(__file__)); PROG = os.path.join(HERE, 'programs')
sys.dont_write_bytecode = True
sys.path.insert(0, PROG)
BINARY = os.path.join(PROG, 'K2_jones')
subprocess.run(['g++', '-w', '-O2', '-std=c++17', '-o', BINARY, BINARY + '.cpp'], check=True)
from K2_alg import L, Jones, P, Xpow, goeritz_signature, inv
from K2_test_C import compare
from G_orientation import orientation
import P_pair as pair
J = Jones(); I = J.I
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261226
random.seed(seed); start = time.time(); failures = 0


def report(ok, text):
    global failures
    failures += not ok
    print(('PASS  ' if ok else 'FAIL  ') + text + '  [%.0f s]' % (time.time() - start), flush=True)


def rw(n, l): return [random.choice([1, -1]) * random.randint(1, n - 1) for _ in range(l)]
def full(k, o=0): return [o + i for i in range(1, k)] * (k if k % 2 == 0 else 2 * k)   # full twist, or its square for odd k
def ceil_div(a, b): return -(-a // b)


def components(w, n):
    p = list(range(n))
    for g in w: i = abs(g) - 1; p[i], p[i + 1] = p[i + 1], p[i]
    seen = set(); c = 0
    for i in range(n):
        if i not in seen:
            c += 1
            while i not in seen: seen.add(i); i = p[i]
    return c


def canonical_top(w, n):
    """Top_K(Q^j/j!) for a braid with even nullity, in one basis of the lattice K; an even number of strands is stabilised first"""
    if n % 2 == 0: w, n = w + [n], n + 1
    q = L(w, n, False); ks = []; kap = []
    for y in q.y:
        a = sum((-1) ** i * z for i, z in enumerate(y)); ks.append([z - a for z in y])
    for k in ks:                               # region coordinates give the values of <k,.> at e_1,...,e_n
        a = [0]
        for z in k: a.append(z - a[-1])
        assert a[-1] == 0; kap.append([a[m] - a[m + 1] for m in range(n)])
    return q.top(Xpow(q.Q(kap, ks), q.nu // 2))


def check_link(w, n):
    """returns (nullity, the value agrees, the coefficient is not 0, the term with T is not 0)"""
    q = L(w, n); nu = q.nu; j = (nu + 1) // 2; v = J(w, n, j + 1); e = sum(1 if g > 0 else -1 for g in w); t = False
    if nu % 2 == 0:                            # Theorem A': the limit of V_L/x^j at s=i, with the signature
        top = canonical_top(w, n); a, b, mu = goeritz_signature(w, n)
        assert top.denominator == 1 if isinstance(top, F) else True
        pred = (-1) ** j * pow(I, (a - b - mu) % 4, P) * q.T * int(top) % P
        pred2 = pow(P - I, (e - n + 1) % 4, P) * int(q.lead_even()) % P          # Theorem A with the unit of the trace formula
        ok = pred == pred2 == v[j]
    else:                                      # Theorem B with the unit of the trace formula
        c, a, b = q.lead_odd(); ok = v[j] == pow(P - I, (e - n + 1) % 4, P) * c % P; t = b != 0
    return nu, ok and not any(v[:j]), v[j] != 0, t


def random_word():
    n = random.randint(3, 7); w = []
    for _ in range(random.randint(1, 3)):
        k = random.randint(2, min(n, 5)); x = full(k, random.randint(0, n - k)); g = rw(n, random.randint(0, 3))
        w += g + (x if random.random() < .5 else inv(x)) + inv(g)
        if random.random() < .5: w += rw(n, random.randint(1, 2))
    return w, n


def large_block():
    n = random.choice([6, 7]); b = random.randint(max(5, n - 1), n); x = full(b, random.randint(0, n - b))
    w = x if random.random() < .5 else inv(x)
    if random.random() < .5:                   # a second block with three or four strands
        k = random.choice([2, 3, 4]); y = full(k, random.randint(0, n - k)); g = rw(n, 2); w = w + g + y + inv(g)
    if n == b == 7 or random.random() < .3: w = w + [random.choice([1, -1]) * random.randint(1, n - 1)] * random.choice([1, 2, 3])
    return w, n


# 1. Theorems A, A' and B
goal = {0: 20, 1: 50, 2: 60, 3: 60, 4: 60, 5: 60, 6: 40}; count = {k: [0, 0, 0] for k in goal}; good = True; tries = 0
while tries < 100000 and any(count[k][0] < goal[k] for k in goal):   # the limits are numbers and not times, so the same seed gives the same links
    tries += 1
    w, n = large_block() if all(count[k][0] >= goal[k] for k in range(5)) or random.random() < .4 else random_word()
    if len(w) > 130: continue
    nu = L(w, n, False).nu
    if nu not in goal or count[nu][0] >= goal[nu]: continue
    nu, ok, nz, t = check_link(w, n); count[nu][0] += 1; count[nu][1] += nz; count[nu][2] += t
    if not ok: good = False; print('   exception:', n, w)
total = sum(c[0] for c in count.values())
report(good and all(count[k][0] >= min(goal[k], 20) for k in goal), "Theorems A, A' (with the signature) and B (with the unit), exact values with sign, on %d random closed braids" % total)
for k in sorted(count): print('        nullity %d: %d links, coefficient not 0 for %d%s' % (k, count[k][0], count[k][1], ', term with T not 0 for %d' % count[k][2] if k % 2 else ''))

# 2. Theorem C on triangulated double branched covers
done = entries = tors = half = 0; eps = set(); nus = {}
fixed = [([1, 2] * 6, 3), ([-1, -2] * 6, 3), ([1, 2, 3] * 4 + [4], 5), ([1, 2, 3, 4] * 10, 5)]
while fixed or done < 23:
    if fixed: w, n = fixed.pop()
    else:
        n = 5; w = []
        for _ in range(random.randint(1, 3)):
            k = random.choice([2, 3, 4]); x = full(k, random.randint(0, n - k)); g = rw(n, random.randint(0, 3)); w += g + (x if random.random() < .6 else inv(x)) + inv(g)
        w += rw(n, random.choice([0, 0, 1])); q = L(w, n, False)
        if q.nu < 2 or len(w) > 45 or not q.Q(): continue
    nu, t, nz, e, l, _ = compare(w, n)
    done += 1; entries += nz; eps |= e; tors += t > 1; nus[nu] = nus.get(nu, 0) + 1; half += any(z.denominator == 2 for z in l.values())
report(eps == {-1} and done >= 10, 'Theorem C: Q = -12 R in the orientation of the program, that is Q = 12 R in the orientation of the paper, for all %d entries that are not 0, on %d links (nullity: number %s; %d with torsion, %d with half-integral linking numbers)' % (entries, done, dict(sorted(nus.items())), tors, half))
hopf, drawn, values = orientation()
report((hopf, drawn) == (1, -1) and values == [('T(3,6)', -1, 12), ('T(4,4)', F(-1, 2), 6), ('T(3,12)', -2, 24)],
       'Theorem C, sign: the program draws sigma_1 as a negative crossing (linking number %d for the closure of sigma_1^2), so its orientation is the opposite one; (link, l(ab;ab) of the program, Q(a,b;a,b)): %s' % (drawn, [(z, str(p), str(q)) for z, p, q in values]))

# 3. Proposition 7.1: the attained values, and the divisibility on random links
def absolute_c(w, n, j):
    q = L(w, n, False); c = abs(int(q.lead_even())); v = J(w, n, j + 1)
    return q.nu, q.T, c, not any(v[:j]) and v[j] in [pow(I, z, P) * c % P for z in range(4)]
words = {}
for line in open(os.path.join(PROG, 'K2_values.txt')):          # the words that the search found
    if 'smallest' in line and line.startswith('(4,'):
        words[line.split("'")[1]] = (eval(line[line.index('[', line.index('strands')):line.rindex(']') + 1]), int(line.split('strands')[1].split()[0]))
a = absolute_c([1, 2] * 6, 3, 1); b = absolute_c(*words['even'], 2); c = absolute_c(*words['odd'], 2)
report(a == (2, 1, 12, True), 'Proposition 7.1: T(3,6) has nullity 2, |Tors| = 1, |c_1| = 12')
report(b == (4, 2, 24, True), 'Proposition 7.1: a braid on %d strands with nullity 4, |Tors| = 2, |c_2| = 24' % words['even'][1])
report(c == (4, 1, 48, True), 'Proposition 7.1: a braid on %d strands with nullity 4, |Tors| = 1, |c_2| = 48' % words['odd'][1])
g = {}; m = 0
while m < 4000:
    w, n = random_word(); q = L(w, n, False)
    if q.nu not in (2, 4): continue
    k = 'nullity 2' if q.nu == 2 else 'nullity 4, |Tors| ' + ('odd' if q.T % 2 else 'even'); g[k] = gcd(g.get(k, 0), abs(int(q.lead_even()))); m += 1
report(all(v % {'nullity 2': 12, 'nullity 4, |Tors| even': 24, 'nullity 4, |Tors| odd': 48}[k] == 0 for k, v in g.items()), 'Proposition 7.1: divisibility on %d random links, common divisors %s' % (m, g))
out = subprocess.run([sys.executable, '-B', os.path.join(PROG, 'K2_int.py')], capture_output=True, text=True).stdout.strip()
report(out == 'gcd of coefficients 12', 'Proposition 7.1: the coefficients of Top(Q^2/2) in the entries of 2l have the ' + out.replace('gcd of coefficients', 'greatest common divisor'))

# 4. Proposition 7.2: torus links
def odd_factorial(z): return 1 if z <= 1 else z * odd_factorial(z - 2)
def factorial(z): return 1 if z <= 1 else z * factorial(z - 1)
ok = all(absolute_c(list(range(1, 2 * k)) * (2 * k * m), 2 * k, k - 1) == (2 * k - 2, 2 * m, m ** k * factorial(2 * k) // factorial(k), True)
         for k, m in ((1, 1), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)))
report(ok, 'Proposition 7.2(1): |c_(k-1)| = m^k (2k)!/k! for T(2k,2km), 8 cases with k at most 4')
ok = all(absolute_c(list(range(1, 2 * h + 1)) * (2 * m * (2 * h + 1)), 2 * h + 1, h) == (2 * h, 1, (4 * m) ** h * odd_factorial(2 * h + 1), True)
         for h, m in ((1, 1), (1, 2), (1, 5), (2, 1), (2, 2), (3, 1)))
report(ok, 'Proposition 7.2(2): |c_h| = (4m)^h (2h+1)!! for T(2h+1,2m(2h+1)), 6 cases with h at most 3')

# 5. Lemma 8.2 and Proposition 8.3
def order(w, n, X): v = J(w, n, X); return next((i for i, z in enumerate(v) if z), X)
ok = True; m = 0; mus = {}
while m < 600:         # discs joined by bands: ribbon links
    n = random.randint(4, 7); mu = random.randint(2, min(6, n)); w = []; c = n
    while c > mu:
        g = rw(n, random.randint(1, 6)); b = g + [random.choice([1, -1]) * random.randint(1, n - 1)] + inv(g)
        if components(w + b, n) == c - 1: w += b; c -= 1
    if not w or len(w) > 80: continue
    q = L(w, n, False); m += 1; mus[mu] = mus.get(mu, 0) + 1
    ok &= q.nu == mu - 1 and not q.Q() and order(w, n, mu + 1) == mu - 1 >= ceil_div(2 * (mu - 1), 3)
report(ok and m > 0, 'Lemma 8.2 on %d ribbon links (components: number %s): nullity mu-1 and Q = 0; the order is exactly mu-1, as Eisermann proved' % (m, dict(sorted(mus.items()))))
ok = True; m = 0; seen = {}
while m < 7000:                     # commutators: links with Q = 0 that need not be slice
    n = random.choice([5, 5, 6]); a, b = [(lambda g, o: g + full(3, o) + inv(g))(rw(n, random.randint(0, 4)), random.randint(0, n - 3)) for _ in (0, 1)]
    w = a + b + inv(a) + inv(b)
    for _ in range(random.randint(0, 3)): g = rw(n, 2); w += g + [random.randint(1, n - 1)] * random.randint(1, 3) + inv(g)
    q = L(w, n, False)
    if not 2 <= q.nu <= 5 or q.Q(): continue
    bound = ceil_div(2 * q.nu, 3); o = order(w, n, bound + 1); ok &= o >= bound; m += 1
    s = seen.setdefault(q.nu, [0, 0]); s[0] += 1; s[1] += o == bound
report(ok and m > 0, 'Proposition 8.3 on %d links with Q = 0 that need not be slice: order at least 2 nu/3; nullity: [links, bound attained] %s' % (m, dict(sorted(seen.items()))))

# 6. Lemma 2.2
a = subprocess.run([sys.executable, '-B', os.path.join(PROG, 'E_lemmas.py'), str(seed)], capture_output=True, text=True, cwd=PROG)
report(a.returncode == 0 and any('Lemma 2.2' in z and z.endswith(': ok') for z in a.stdout.splitlines()), 'Lemma 2.2 on 200 random closed braids, crossing by crossing, exact')

# 7. The limits with their signs, concordance, mirror images, the link of Lemma 8.7 and divisibility
def signature(w, n, rev=()):
    """signature of the closed braid (positive trefoil: -2) from the Goeritz form; rev: strands whose components are reversed"""
    a, b, mu = goeritz_signature(w, n); s = a - b - mu
    if rev: s += 2 * sum(linking(w, n)[i][k] for i in rev for k in range(n) if k not in rev)   # Murasugi: reversing K' adds 2 lk(K', rest)
    return s


def linking(w, n):
    """linking numbers of a pure braid, component k starts at strand k"""
    p = list(range(n)); m = [[0] * n for _ in range(n)]
    for g in w: i = abs(g) - 1; a, b = p[i], p[i + 1]; m[a][b] += 1 if g > 0 else -1; m[b][a] = m[a][b]; p[i], p[i + 1] = b, a
    assert p == list(range(n)); return [[z // 2 for z in r] for r in m]


def signed(w, n):
    """(nullity, |Tors|, the integer i^(-sign) lim for even nullity or i^(-sign-1) lim for odd nullity) from the Kauffman states"""
    nu = L(w, n, False).nu; j = (nu + 1) // 2; v = J(w, n, j + 1); assert not any(v[:j])
    e = sum(1 if g > 0 else -1 for g in w)
    c = v[j] * pow(I, (-signature(w, n) - nu % 2) % 4, P) % P
    return nu, L(w, n, False).T, c - P if c > P // 2 else c


def exact_bases(w, n):
    """bases (B1) of the two kernels for one basis of K, for odd n"""
    q = L(w, n); ks = [[z - sum((-1) ** i * u for i, u in enumerate(y)) for z in y] for y in q.y]; kap = []; ys = []
    for k in ks:
        a = [0]
        for z in k: a.append(z - a[-1])
        f = [a[m] - a[m + 1] for m in range(n)]; kap.append([f[m] - f[0] * (-1) ** m for m in range(n)]); ys.append([z - k[0] for z in k])
    q.kap, q.y = kap, ys; return q


def odd_top(w, n):
    """|Tors| Top_K( Q^(j-1)/(j-1)! A + Q^(j-2)/(j-2)! T ) modulo P"""
    if n % 2 == 0: w, n = w + [n], n + 1
    q = exact_bases(w, n); q.D = -q.T; return q.lead_odd()[0]


ok = True; m = {}; tries = 0
while tries < 20000 and any(m.get(k, 0) < 40 for k in (1, 2, 3, 4)):
    tries += 1; w, n = random_word()
    if len(w) > 60: continue
    nu = L(w, n, False).nu
    if not 1 <= nu <= 4 or m.get(nu, 0) >= 40: continue
    m[nu] = m.get(nu, 0) + 1; j = (nu + 1) // 2; mirror = [-g for g in w]
    x = signed(w, n)[2]; y = signed(mirror, n)[2]
    ok &= y == (x if (j + nu) % 2 == 0 else -x)                                        # the limit of the mirror image is (-1)^j times the conjugate
    for u, c in ((w, x), (mirror, y)):
        top = (-1) ** j * L(u, n, False).T * int(canonical_top(u, n)) if nu % 2 == 0 else (-1) ** (j + 1) * odd_top(u, n)
        ok &= (c - top) % P == 0
report(ok and all(m.get(k, 0) >= 40 for k in (1, 2, 3, 4)), "Theorems A' and B with their signs (common bases) for links and their mirror images, nullity: number %s" % dict(sorted(m.items())))


def is_odd_square(x, y):
    """is x/y the square of a quotient of odd integers?"""
    g = gcd(x, y); x, y = abs(x) // g, abs(y) // g
    return all(isqrt(z) ** 2 == z and z % 2 for z in (x, y))


ok = True; m = {2: 0, 4: 0}; differ = 0; tries = 0
while tries < 60000 and min(m.values()) < 150:
    tries += 1; w, n = random_word()
    if len(w) > 45 or n > 5: continue
    nu = L(w, n, False).nu
    if nu not in m or m[nu] >= 150: continue
    x = signed(w, n)
    if not x[2]: continue
    c = components(w, n); g = [n] + rw(n + 1, random.randint(2, 7)); b = g + [random.choice([1, -1]) * random.randint(1, n)] + inv(g)
    if components(w + b, n + 1) != c or components(b, n + 1) != n: continue
    p = list(range(n + 1))
    for h in b: i = abs(h) - 1; p[i], p[i + 1] = p[i + 1], p[i]
    if p[n] == n: continue                                                              # the band must join the new circle to the link
    y = signed(w + b, n + 1); m[nu] += 1; differ += x[2] != y[2]
    ok &= y[0] == nu and y[2] != 0 and (x[2] > 0) == (y[2] > 0) and is_odd_square(x[2], y[2]) and signature(w, n) == signature(w + b, n + 1) and isqrt(x[1] * y[1]) ** 2 == x[1] * y[1]
report(ok and min(m.values()) >= 150, 'Theorem 7.8 and Lemma 7.7 on concordant pairs with coefficients that are not 0, nullity: number %s; the coefficients differ for %d pairs' % (m, differ))
w = [-1, -1] + [-1, -2] * 6; g = [-3, 2, -3, -2, -2, -2, -1]; x, y = signed(w, 3), signed(w + g + [2] + inv(g), 4)
report((x[0], y[0], abs(x[2]), abs(y[2])) == (1, 1, 14, 302), 'Remark 7.12: concordant links of nullity 1 with the values %d and %d' % (x[2], y[2]))


def order_pair(w, n, g, s):
    # the closures of w and of w g s g^-1 on one more strand: concordant links with different orders at t=-1
    wide = w + g + [s] + inv(g); free = w + g + inv(g); out = []
    good = pair.jones(free, n + 1) == pair.pmul(pair.jones(w, n), {1: -1, -1: -1})     # without the letter s: a split trivial circle
    p = pair.perm(wide, n + 1); good &= pair.perm(w, n) == list(range(n)) and p[n] != n and components(wide, n + 1) == n
    for u, k in ((w, n), (wide, n + 1)):
        nu, t, c = signed(u, k); o, lim = pair.lim(pair.jones(u, k)); d = pair.alexander(u, k); sg = signature(u, k)
        predicted = [(1, 0), (0, 1), (-1, 0), (0, -1)][(sg + 1) % 4]; first = lim if o == 1 else (0, 0)       # Remark 4.4: i^(sign+1) (|Tors| - 6 Delta''(1))
        good &= nu == 1 and o == order(u, k, 4) and d[1] == t and c == t - 6 * d[2] and first == (predicted[0] * c, predicted[1] * c) and (c - odd_top(u, k)) % P == 0
        out.append((o, t, sg, c, int(d[2])))
    return good, out


M = [1] * 12 + [-2, -1] * 6; a = order_pair(M, 3, [3, -2, -2], 3)
b = order_pair([2, 1, 3, 2, 2, 1, 3, 2, 1, 1, -3, -3, -3, -3], 4, [-2, -4, -4, -4], 3)
report(a == (True, [(2, 12, -3, 0, 2), (1, 12, -3, -96, 18)]) and b == (True, [(2, 12, -2, 0, 2), (1, 12, -2, -96, 18)]) and pair.jones(M, 3) == {-12: 1, -2: 1, 2: 1, 12: 1} and pair.lim(pair.jones(M + [3, -2, -2, 3, 2, 2, -3], 4))[1] == (96, 0),
       "Remark 7.12: two concordant pairs of nullity 1 with different orders at t=-1; (order, |Tors|, signature, |Tors|-6 Delta''(1), Delta''(1)): %s and %s" % (a[1], b[1]))
ok = all(pair.lim(pair.jones([2, 1, 3, 2] * 2 + [1 if x > 0 else -1] * abs(x) + [3 if y > 0 else -3] * abs(y), 4)) == (1, [(z, 0), (0, z), (-z, 0), (0, -z)][(3 - x - y) % 4])
         for x in range(-5, 6) for y in range(-5, 6) for z in [x * y + 8] if z)
report(ok, "Section 10.2: Sakuma's formula with its sign for the parallel links K(x,y) of the Hopf link, |x|, |y| at most 5")

w = [-1, 3, -1, -2, -1, -2, -1, -2, -1, 1, -3, 1, -2, 1, 1, 2, -2, 1, 1, 2, 1, 2, 1, 2, -1, 2, 3, 2, -2, -2, -1, -1, -2, -3]
x = signed(w, 4); lk = linking(w, 4); star = [-g for g in w]; rev = (2, 3)
sg = [-1 if k in rev else 1 for k in range(4)]; lk2 = [[sg[i] * sg[k] * z for k, z in enumerate(r)] for i, r in enumerate(linking(star, 4))]
y = signed(star, 4)
report(x == (2, 2, 24) and y == (2, 2, -24) and signature(w, 4) == signature(star, 4, rev) == 1 and lk == lk2 == [[0, 0, 2, -2], [0, 0, 1, -2], [2, 1, 0, 0], [-2, -2, 0, 0]],
       'Example 7.11: the value is %d for L and %d for the mirror image; after reversing two components of the mirror image the linking numbers and the signature are those of L' % (x[2], y[2]))

z = [1, 2] * 6; z2 = [-2] + [3, 4] * 6 + [2]; w = z + z2 + inv(z) + inv(z2) + [-3]; q = L(w, 5, False); v = J(w, 5, 4)
v = [(u * pow(P - I, (sum(1 if g > 0 else -1 for g in w) - 4) % 4, P)) % P for u in v]
report(len(w) == 53 and (q.nu, q.T) == (3, 1) and not q.Q() and v[0] == v[1] == 0 and v[2] in [pow(I, k, P) * 288 % P for k in range(4)], 'Lemma 8.7: the link L_E has nullity 3, |Tors| = 1, Q = 0 on K, order 2 and |c_2| = 288')

ok = True; m = {}; g = {}; tries = 0
while tries < 30000 and any(m.get(k, 0) < lim for k, lim in ((2, 500), (4, 500), (6, 60))):
    tries += 1; w, n = large_block() if m.get(2, 0) >= 500 and random.random() < .6 else random_word()
    q = L(w, n, False)
    if q.nu not in (2, 4, 6) or m.get(q.nu, 0) >= 500: continue
    j = q.nu // 2; c = abs(int(q.lead_even())); m[q.nu] = m.get(q.nu, 0) + 1; ok &= c % (6 * 2 ** j) == 0 and (q.T % 2 == 0 or c % (3 * 4 ** j) == 0)
report(ok and m.get(6, 0) >= 60, 'Theorem 7.13(a) on random links, nullity: number %s' % dict(sorted(m.items())))
report([gcd(gcd(6720, 1728), 2880), gcd(gcd(1680, 1728), 1440), gcd(240, 144), gcd(120, 144)] == [192, 48, 48, 24], 'Theorem 7.13(b): the greatest common divisors for nullity 4 and 6 from the values of Proposition 7.2')

J.p.stdin.close(); J.p.wait(); os.remove(BINARY)
print('%s, seed %d, %.0f seconds' % ('ALL CHECKS PASSED' if not failures else '%d CHECKS FAILED' % failures, seed, time.time() - start))
sys.exit(bool(failures))
