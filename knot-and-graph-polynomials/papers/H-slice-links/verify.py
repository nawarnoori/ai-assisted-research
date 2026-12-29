#!/usr/bin/env python3
"""Quick checks of the statements of paper H, version m, and of its supplement. usage: python3 verify.py [seed]
Needs Python 3 and g++ (five programs are compiled in the folder programs and removed again).
The program prints PASS or FAIL for each check. All samples have fixed sizes, so the same seed gives the same links.
Theorem 1 uses the programs S1_*, S2_*, S4_* and E_lemmas.py; Theorems 3 to 6 use G_check.py, T1_*, T4_*, T5_*, M1_* and M2_*.
The checks of the lemmas of the supplement use T4_reversal.py, M1_* and M3_repair.py. Numbers with S belong to the supplement."""
import ast, os, random, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); PROG = os.path.join(HERE, 'programs')
sys.dont_write_bytecode = True
sys.path.insert(0, PROG); os.chdir(PROG)
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261227
random.seed(seed); start = time.time(); failures = 0


def report(ok, text):
    global failures
    failures += not ok
    print(('PASS  ' if ok else 'FAIL  ') + text + '  [%.0f s]' % (time.time() - start), flush=True)


def run(*a, **k): return subprocess.run([sys.executable, '-B', a[0]] + [str(z) for z in a[1:]], capture_output=True, text=True, **k)
def compiled(name):
    b = os.path.join(PROG, name); subprocess.run(['g++', '-w', '-O2', '-std=c++17', '-o', b, b + '.cpp'], check=True); return b
def feed(lines, *cmd): return subprocess.run([str(z) for z in cmd], input=''.join(lines), capture_output=True, text=True).stdout.splitlines(True)
def read(name): return open(name).readlines()
def rw(n, l): return [random.choice([1, -1]) * random.randint(1, n - 1) for _ in range(l)]
def inv(w): return [-g for g in reversed(w)]


binaries = [compiled(z) for z in ('S1_order', 'S2_bracket', 'T1_w', 'T1_delta', 'T5_bracket')]
trace, kauffman, power, delta, _ = binaries
import S2_links
import T5_lib as T

print('--- Theorem 1 (order at t = -1)')
# 1. Lemmas 2.1 and 2.2: the operators h_i and the trace formula, exact, against the Kauffman bracket
def padd(p, q, c=1, e=0):
    for k, v in q.items():
        p[k + e] = p.get(k + e, 0) + c * v
        if not p[k + e]: del p[k + e]
    return p
def h(i, v):                                        # v: dictionary subset (bit mask) -> polynomial in t; i = 1, ..., n-1
    a, b, r = 1 << (i - 1), 1 << i, {}
    for I, p in v.items():
        if bool(I & a) == bool(I & b): continue
        J = I & ~(a | b); e = 1 if I & a else 0     # e_i -> t(e_i+e_(i+1)), e_(i+1) -> e_i+e_(i+1)
        for K in (J | a, J | b): padd(r.setdefault(K, {}), p, 1, e)
    return {I: p for I, p in r.items() if p}
def plus(u, v, c=1, e=0):
    r = {I: dict(p) for I, p in u.items()}
    for I, p in v.items(): padd(r.setdefault(I, {}), p, c, e)
    return {I: p for I, p in r.items() if p}
ok = True
for n in (2, 3, 4, 5):
    for I in range(1 << n):
        v = {I: {0: 1}}
        for i in range(1, n):
            ok &= h(i, h(i, v)) == plus(h(i, v), h(i, v), 1, 1)
            for j in range(1, n):
                if abs(i - j) == 1: ok &= h(i, h(j, h(i, v))) == plus({}, h(i, v), 1, 1)
                if abs(i - j) >= 2: ok &= h(i, h(j, v)) == h(j, h(i, v))
report(ok, 'Lemma 2.1: the relations of the operators h_i, exact, for n = 2, ..., 5')
def trace_formula(w, n):
    total = {}
    for I in range(0, 1 << n, 2):                   # the subsets without the first strand
        v = {I: {0: 1}}
        for g in reversed(w): v = plus(v, h(abs(g), v), -1, 0 if g > 0 else -1)
        padd(total, v.get(I, {}), 1, bin(I).count('1'))
    return total
ok = True; m = 0
words = [(n, rw(n, random.randint(1, 10))) for n in [random.randint(2, 5) for _ in range(150)]]
diagrams = [T.braid(n, w) for n, w in words]; brackets = T.brackets([(str(q), d) for q, d in enumerate(diagrams)])
for q, (n, w) in enumerate(words):
    V = T.jones(brackets[str(q)], T.link_data(diagrams[q])[1]); p = trace_formula(w, n)
    a = {2 * k: v for k, v in p.items()}; z = {k - min(V): v for k, v in V.items()}; mirror = {max(V) - k: v for k, v in V.items()}
    a = {k - min(a): v for k, v in a.items()}; m += 1
    ok &= a in (z, {k: -v for k, v in z.items()}, mirror, {k: -v for k, v in mirror.items()})
report(ok, 'Lemma 2.2: the trace formula on %d random closed braids, exact polynomials, up to a unit and the convention for the sign of a crossing' % m)

# 2. the algebra of Sections 4, 5 and 7
a = run('E_lemmas.py', seed)
report(a.stdout.count(': ok') == 3 and 'FAIL' not in a.stdout and a.returncode == 0, 'Lemma 5.1: the calculation by hand, line by line; formula (9), the conjugation before the limit; exact')
a = [run('S1_quandle.py', n) for n in (2, 3, 4, 5)]
report(all('quandle action identity: True' in z.stdout and 'FAIL' not in z.stdout and z.returncode == 0 for z in a), 'Lemma 5.1, exact, first program, n = 2, 3, 4, 5')
a = [run('S2_symbols.py', 2, 20, seed), run('S2_symbols.py', 3, 10, seed)]
report(all('Lemma 3: ok' in z.stdout and 'Lemma 1 and equations (*): ok' in z.stdout and z.returncode == 0 for z in a), 'Lemma 5.1, and Lemmas 4.1 and 4.2 on 30 random braids, exact, second program, from the braid operators')
a = run('S4_invariant.py').stdout
report(a.count('F invariant under all s_i: True') == 4 and '40 random 3-braids: 0' in a, 'Proposition 7.1(c): the invariant functions F_1, F_2 for n = 2, ..., 5')

# 3. the order on links with condition (M)
def components(w, n):
    p = list(range(n))
    for g in w: i = abs(g) - 1; p[i], p[i + 1] = p[i + 1], p[i]
    seen = set(); c = 0
    for i in range(n):
        if i not in seen:
            c += 1
            while i not in seen: seen.add(i); i = p[i]
    return c
lines = []; mus = {}
while len(lines) < 600:                             # discs joined by bands: ribbon links
    n = random.randint(4, 7); mu = random.randint(2, min(6, n)); w = []; c = n
    while c > mu:
        g = rw(n, random.randint(1, 6)); b = g + rw(n, 1) + inv(g)
        if components(w + b, n) == c - 1: w += b; c -= 1
    if not w or len(w) > 80: continue
    lines.append('r%d %d %d %s\n' % (len(lines), n, mu, ' '.join(map(str, w)))); mus[mu] = mus.get(mu, 0) + 1
out = [dict(y.split('=') for y in z.split()[1:]) for z in feed(lines, trace)]
report(len(out) == 600 and all(int(f['order']) == int(f['mu']) - 1 for f in out), 'Theorem 1 on 600 ribbon links (components: number %s): order exactly mu-1' % dict(sorted(mus.items())))
bad = 0; mus = {}; squares = True                   # links tied into knots with framing 0; the order from the trace formula
for z in feed(read('S1_infect_in.txt') + read('S1_infectband_in.txt'), trace):
    f = dict(y.split('=') for y in z.split()[1:]); m = int(f['mu']); o = int(f['order']); mus[m] = mus.get(m, 0) + 1; bad += o != m - 1
    squares &= int(f['c'].split(',')[o]) % 32 in {e * q % 32 for e in (1, -1) for q in (1, 9, 17, 25)}
report(not bad and set(mus) == {3, 4, 5}, 'Theorem 1 on %d links obtained by infection, not ribbon by construction (components: number %s): order exactly mu-1' % (sum(mus.values()), dict(sorted(mus.items()))))
report(squares, 'for these links the leading coefficient is an odd square modulo 32, up to sign')
bad = 0; mus = {}; m4 = 0
for name, number in (('1', 40), ('2', 40), ('21', 15), ('22', 10)):   # doubles and fusions; the order from the Kauffman bracket
    lines = random.sample(read('S2_tests_%s.links' % name), number)
    for l, z in zip(lines, feed(lines, kauffman)):
        f = l.split(); k = S2_links.Link([(f[i], int(f[i + 1])) for i in range(1, len(f), 2)]); mus[k.mu] = mus.get(k.mu, 0) + 1
        bad += z.split()[:3] != [f[0], 'order', str(k.mu - 1)]
        if len(k.cr) < 60: m4 += 1; bad += k.milnor(4, True) is not None
report(not bad and set(mus) == {3, 4, 5}, 'Theorem 1 on %d Whitehead and Bing doubles and fusions of them (components: number %s): order exactly mu-1; no Milnor number of length at most 4 for the %d links with fewer than 60 crossings' % (sum(mus.values()), dict(sorted(mus.items())), m4))
table = {'BDwhitehead': (4, 30, 2), 'fuse3Wh10': (3, 30, 1), 'BDbor': (6, 36, 3), 'f294_author_letters_+-': (4, 38, 2), 'fuse3Bor46': (3, 40, 1)}
lines = [l for l in read('S2_refute.links') if l.split()[0] in table]; good = len(lines) == 5
for l, z in zip(lines, feed(lines, kauffman)):
    f = l.split(); k = S2_links.Link([(f[i], int(f[i + 1])) for i in range(1, len(f), 2)])
    good &= (k.mu, len(k.cr), int(z.split()[2])) == table[f[0]] and k.alex(random) == k.mu - 1
words = run('G_check.py', 'words', seed)
report(words.returncode == 0 and 'words: no failure' in words.stdout, 'Section 8: the five printed words are the diagrams of S2_refute.links; the bands of the three fusions are where the text says, and the numbers of components are 4, 3 and 6, 3, 4')
bands = run('V10_bands.py')
report(bands.returncode == 0 and bands.stdout == open('V10_bands.out').read() and 'before the slide: False' in bands.stdout and 'places: True' in bands.stdout, 'Section 8: f294 without its last two crossings is BDbor; the clasp is carried around the braid by 130 elementary moves, each checked, and the plane diagrams at the end are the same')
report(good, 'Proposition 8.1 and its table: five links with maximal Alexander nullity (Lemma 8.2; here at random values) and the orders 2, 1, 3, 2, 1, smaller than mu-1')

print('--- Theorems 2 to 6 (the value of the quotient at t = -1)')
# 4. the factorisations and the congruences, with whole polynomials; G_check.py says in its first lines what each part does
def new_part(name):
    z = run('G_check.py', name, seed); c = {l[10:].strip(): int(l[:9]) for l in z.stdout.splitlines() if l[:9].strip().isdigit()}
    return c, z.returncode == 0 and name + ': no failure' in z.stdout
c, good = new_part('two')
report(good, 'Lemma 11.1 on %d closed braids with 2 components, %d with linking number not 0; Theorem 5 with the factorisation, Q(1) = k^2 and Q_0(1) = a_3/4 for the %d with V(-1) = 0: %s'
       % (c.get('Lemma 11.1', 0), c.get('Lemma 11.1, linking number not 0', 0), c.get('Theorem 5: the congruence', 0), '; '.join('%s: %d' % (k.replace(' modulo 32', ''), v) for k, v in c.items() if k.startswith('l = '))))
c, good = new_part('pretzel')
report(good, 'Theorem 5 and Proposition 12.1 on %d pretzel links with V(-1) = 0, %d of them with linking number 0; P(-6,10,15) has W(-1) = -431' % (c.get('Theorem 5 and Proposition 12.1 on pretzel links', 0), c.get('pretzel links with l = 0', 0)))
c, good = new_part('three')
report(good, 'Theorem 6 with the factorisation and Q(1), and Lemma 9.2(a), on %d links with 3 components and linking numbers 0: %s' % (c.get('Theorem 6: the congruence', 0), '; '.join('%s for %d' % (k, v) for k, v in c.items() if k.startswith('sum of'))))
c, good = new_part('sublinks')
report(good, 'Theorem 3 with the factorisation, Theorem 4 modulo 128, Lemma 9.2(b) and the divisibility of Phi_S for every S on %d links with (M), 2 to 4 components; the two sides of Theorem 4 differ for %d, and modulo 256 for %d' % (c.get('Theorem 4 modulo 128', 0), c.get('the two sides of Theorem 4 differ', 0), c.get('they differ modulo 256', 0)))
c, good = new_part('examples')
report(good, 'Section 13.1: three 0-framed parallels of the figure-eight knot (5, 25, 509) and of the trefoil (-3, -23, 261): the two sides of Theorem 4 differ by 384 = 3*128; the closure of (s2 s1^2 s2)^4 s1 with l = 8')
# 4a. the values W(-1) for larger samples
names = {'rib2': 'ribbon links, 2 components', 'rib3': 'ribbon links, 3 components', 'rib4': 'ribbon links, 4 components', 'bdry': 'boundary links, 2 components',
         'wh2': 'Whitehead doubles, 2 components', 'wh3': 'Whitehead doubles, 3 components', 'bing2': 'Bing doubles of knots', 'inf2': 'infected ribbon links, 2 components', 'inf3': 'infected ribbon links, 3 components'}
total = nontrivial = three = 0; ok = eight = True; missing = []
for fam, number in (('rib2', 500), ('rib3', 400), ('rib4', 150), ('bdry', 200), ('wh2', 300), ('wh3', 200), ('bing2', 60), ('inf2', 250), ('inf3', 150)):
    z = run('T5_test.py', fam, number, seed); c = ast.literal_eval(z.stdout[z.stdout.rindex('{'):])
    ok &= z.returncode == 0 and c['links'] > 0 and all(c.get(k, 0) == 0 for k in ('LINKING', 'W not Laurent', 'FAIL mod16', 'FAIL mod32', 'FAIL C mod64')) and c['W odd'] == c['links'] and c.get('C differs mod 128', 0) == 0
    if fam.startswith('rib'): eight &= c['W=1 mod 8'] == c['links']
    total += c['links']; nontrivial += c.get('nontrivial', 0); three += c.get('C nontrivial', 0)
    print('        %s: %d links, W(-1) different from the product for %d' % (names[fam], c['links'], c.get('nontrivial', 0)))
report(ok and nontrivial > 100, 'Theorems 1, 3, 4 on %d links with (M): W is a Laurent polynomial with W(1) = 1 and W(-1) odd, and the congruences modulo 32 and 128 hold; W(-1) is not equal to the product for %d links, and the two sides of Theorem 4 are different for %d' % (total, nontrivial, three))
report(eight, 'Theorem 2: W(-1) = 1 modulo 8 for all ribbon links among them')
z = run('T5_test.py', 'control2', 3000, seed); c = ast.literal_eval(z.stdout[z.stdout.rindex('{'):])
report(z.returncode == 0 and c.get('FAIL mod16', 0) == 0, 'control, closed braids with 2 components and linking number 0, not chosen for (M): W is a Laurent polynomial for %d of %d, and then the congruence holds modulo 16 (formula (4)) and fails modulo 32 for %d' % (c['links'] - c.get('W not Laurent', 0), c['links'], c.get('FAIL mod32', 0)))

# 5. locally flat discs, with the power series at t = -1 (program of the author)
lines = run('T1_gen2.py', 'topsl', 1, 40, 22).stdout.splitlines(True); out = feed(lines, power, 2); ok = len(out) == len(lines) == 40; diff = 0
for l in out:
    x = {k: int(v) for k, v in (y.split(':') for y in l.split('|')[1].split())}; full = max(x, key=len); q = 1
    for k in full: q *= x[k]
    ok &= (x[full] - q) % 32 == 0 and x[full] % 8 == 1; diff += x[full] != q
report(ok, 'Theorem 2 on 40 links that bound disjoint locally flat discs (infections of ribbon links by Whitehead doubles): both congruences; W(-1) is not equal to the product for %d' % diff)

# 5a. the boundary of an annulus with framing 0 along a knot J, and the linking number of the first pretzel link
knots = {'3_1': (2, [1] * 3, 1), '4_1': (3, [1, -2, 1, -2], -1), '5_1': (2, [1] * 5, 3), '5_2': (3, [1, 1, 1, 2, -1, 2], 2),
         '6_2': (3, [-1, -1, -1, 2, -1, 2], -1), '6_3': (3, [-1, -1, 2, -1, 2, 2], 1), '7_1': (2, [1] * 7, 6)}      # strands, braid word, a_2
events = {}
for k, (n, w, a) in knots.items():
    writhe = sum(1 if g > 0 else -1 for g in w)          # two parallel strands with the framing of the diagram, corrected by full twists
    events[k] = T.cable(T.braid(n, w), [2], {(n - 1, 0): lambda p, r=writhe: T.fulltwist(2, p, -r)})
got = T.brackets(list(events.items())); values = {}; ok = True
for k, e in events.items():
    c, writhe, lk = T.link_data(e); values[k] = T.at(T.W(T.jones(got[k], writhe), 2), -1); ok &= c == 2 and lk[0][1] == 0 and values[k] == 1 - 24 * knots[k][2]
report(ok and list(values.values()) == [-23, 25, -71, -47, 25, -23, -143], 'Theorem 3, boundaries of annuli with framing 0: W(-1) = 1 - 24 a_2(J): %s' % values)
f = read('T4_pretzel.links')[0].split(); c, _, lk = T.link_data([(f[i], int(f[i + 1])) for i in range(1, len(f), 2)])
report(f[0] == 'P_2_-3_-6' and c == 2 and abs(lk[0][1]) == 4, 'Section 12: the linking number of P(2,-3,-6) is %d, up to orientation' % lk[0][1])

# 6. Lemma 9.2
z = run('T5_order.py', 'rib3,wh3,bdry,inf3', 25); lines = [l for l in z.stdout.splitlines() if 'violations' in l]
report(z.returncode == 0 and len(lines) == 4 and all('violations of Lemma 3: 0 ;' in l for l in lines), 'Lemma 9.2: (t-1)^(2|S|) divides Y_S for all sublinks of 100 links in four families')

# 7. Section 12
def symmetric(): return [random.randint(-50, 50) for _ in range(random.randint(1, 12))]
ok = True
for _ in range(2000):
    a = symmetric(); one = a[0] + 2 * sum(a[1:]); second = 2 * sum(j * j * z for j, z in enumerate(a))
    minus = a[0] + 2 * sum((-1) ** j * z for j, z in enumerate(a) if j); im = a[0] + 2 * sum((-1) ** (j // 2) * z for j, z in enumerate(a) if j and j % 2 == 0)
    ok &= (one - im) % 2 == 0 and (one - 6 * second - minus + 4 * (one - im)) % 32 == 0
report(ok, 'Lemma 12.4 on 2000 random symmetric polynomials')
z = run('T5_montesinos.py'); c = ast.literal_eval(z.stdout[z.stdout.rindex('{'):])
report(z.returncode == 0 and c['links'] == c['Lemma 4 ok'] == c['Lemma 5 ok'] == c['Lemma 6 ok'] == 317 and c['lk 0'] == c['lk 0, equivalence of Prop 7 ok'] == 139, 'Lemmas 12.2, 12.3, 12.4 on 317 pretzel links, with Delta from the formula for Seifert manifolds; the equivalence in Proposition S5.1 for the 139 with linking number 0, where the congruence modulo 32 fails for %d' % c['lk 0, fail mod 32'])
z = ''.join(feed(run('T4_pretzel.py', 'links').stdout.splitlines(True), power, 3)); open('T4_pretzel.new', 'w').write(z)
z = run('T4_pretzel.py', 'T4_pretzel.new').stdout; os.remove('T4_pretzel.new')
report(z == open('T4_pretzel.txt').read() and all(k in z for k in ('01:-11', '01:-23', '01:-279')), 'Section 12: the three pretzel links of the check, both sides -11, -23, -279')
lines = run('T1_gen.py', 'wdouble', seed % 1000, 150, 14).stdout.splitlines(True); open('T1_d.new', 'w').writelines(feed(lines, delta, 14, 300)); open('T1_w.new', 'w').writelines(feed(lines, power, 3))
z = run('T1_delta.py', 'T1_d.new', 'T1_w.new', 0); os.remove('T1_d.new'); os.remove('T1_w.new'); c = eval(z.stdout[z.stdout.index('{'):z.stdout.index('}') + 1])
good = c.get('formula ok', 0); ok = good > 50 and not any('FAILS' in k or 'False' in k and ('|D(-1)|' in k or 'mod32' in k) for k in c) and c['|D(-1)|=|V1V2| True'] == good
report(z.returncode == 0 and ok, 'Lemmas 12.2, 12.3 and Proposition 12.1 under (M) on %d Whitehead doubles with 2 components, with Delta computed from the diagram; Delta is not constant for %d' % (good, c.get('Delta not constant', 0)))

# 8. the examples of Section 13
z = feed(read('T4_examples.links'), power, 3)
report(z == read('T4_examples.out'), 'Section 13.1: two examples given by diagrams, and two further links (rib22_4285, braid1_6317) that are not in the paper: %s' % '; '.join(l.split()[0] + ' ' + l.split('|')[1].strip() for l in z))
def poly(p, z): return sum(c * z ** k for k, c in p.items())
a = {8: -1, 6: 2, 4: -3, 2: 4, 0: -3, -2: 4, -4: -3, -6: 2, -8: -1}; b = {6: 1, 4: -2, 2: 2, 0: -2, -2: 3, -4: -2, -6: 2, -8: -1}
report((poly(a, 1j), poly(b, 1j)) == (-23, -15) and (poly(a, 1), poly(b, 1)) == (1, 1), 'Section 13.1: the polynomials that Eisermann prints for 10n36 and 10n57 have the values -23 and -15 at q = i')

print('--- The supplement')
# 9. Lemma S7.1
lines = run('T4_reversal.py', 300).stdout.splitlines(True); ok = True; count = {'bar': 0, 'rot': 0, 'vert': 0}; wrong = dict(count)
for l in feed(lines, power, 3):
    k = 'bar' if l.startswith('bar') else 'rot' if l.startswith('rot') else 'vert'; count[k] += 1; v = [y.split(':')[1] for y in l.split('|')[1].split()]
    x = l.split('|')[0].split(); broken = x[-1] != '1' or any(y.startswith('pole') for y in v)
    if not broken: y = {p: int(q) for p, q in (y.split(':') for y in l.split('|')[1].split())}; full = max(y, key=len); q = 1
    if not broken:
        for j in full: q *= y[j]
        broken = (y[full] - q) % 32 != 0 or y[full] % 8 != 1
    wrong[k] += broken
report(count == {'bar': 300, 'rot': 300, 'vert': 300} and wrong['bar'] == 0 and wrong['rot'] > 0 and wrong['vert'] > 0, 'Lemma S7.1: the closures of 300 string links times their inverse satisfy Theorem 2; for two wrong inverses %d and %d of 300 closures do not have linking numbers 0, a Laurent polynomial W and the congruences' % (wrong['rot'], wrong['vert']))

# 10. the steps of the first proof of the rule for linking number 0; the programs stop with an error if an identity fails
def mu_table(name, sample=1):                       # the counts that M1_test.py prints for the files name.links and name.out
    z = run('M1_test.py', name, sample); c = ast.literal_eval(z.stdout[z.stdout.index('{'):z.stdout.index('}') + 1]) if z.returncode == 0 else {}
    return c, z.returncode == 0 and c.get('COUNTEREXAMPLE', 0) == 0
z = run('M1_lie.py').stdout
report(z == open('M1_lie.txt').read() and z.count('congruent mod 2: True') == 3 and [l.split()[-1] for l in z.splitlines() if l.startswith('degree')] == ['1', '0', '3'],
       'Section S8.2: the ranks 1, 0, 3 of D_3, D_4, D_5, and Lemma S8.4(a) on a basis of D_5')
z = run('M1_check.py', 400, seed); c = dict((l.rsplit(' ', 1)[0].strip(), int(l.rsplit(' ', 1)[1])) for l in z.stdout.splitlines()[1:] if l.rsplit(' ', 1)[1].isdigit())
report(z.returncode == 0 and c['string links, lk 0'] == 400 and c['mu(1122) != 0'] > 50, 'Lemmas S8.1(b), (c), S8.3, S8.4(a) on 400 random string links with linking number 0, %d of them with mu(1122) not 0' % c.get('mu(1122) != 0', 0))
z = run('M3_repair.py', 200, seed); c = dict((l.rsplit(' ', 1)[0], int(l.rsplit(' ', 1)[1])) for l in z.stdout.splitlines()[:-1])
report(z.returncode == 0 and 'no failure' in z.stdout, 'Lemma S8.2 on %d string links, %d of them with mu(1122) not 0; Lemma S8.4(a) for the %d with 4 | mu(1122)' % tuple(c['det 0 ' + k] + c['random ' + k] for k in ('all', 'm != 0', '4 | m')))
z = run('M1_stack.py', 12, 60, 200); rows = [l for l in z.stdout.splitlines() if l.startswith('mu ')]; c = [l for l in z.stdout.splitlines() if l.startswith('string links')]
want = [(4, 4, 5, 0), (4, 5, 4, 1), (-4, -4, -5, 0), (-4, -5, -4, 1)]; ok = z.returncode == 0 and len(rows) == 4
for m, e1, e2, cut in want:
    word = [1, -3, -2, 3, 1, -2, -3, 1, 2, 2]; word = word if m > 0 else [-x for x in word]
    ok &= any(l.startswith('mu %d mu(211112) %d mu(122221) %d | word %s n 4 cut %d | V1(-1),V2(-1) 1 1 ' % (m, e1, e2, word, cut)) and '| W 17 | V_L(-1)=0: True | (W-v) mod 32: 16' in l for l in rows)
report(ok, 'Section S8.4: the table of the four string links; Lemmas S8.4(b), S8.5 and the claim in S8.6 on %s string links with V(-1) = 0; Lemma S8.6 and the additivity in Lemma S8.2 on 60 pairs' % (c[0].split()[-1] if c else 0))
print('--- Theorem 5 for linking number 0, with Milnor invariants')
# 11. W(-1) from the power series, mu(1122) from the diagram
ok = True; text = []
for name, source in (('pretzel links', 'M1_pretz.links'), ('closed braids', 'M1_ctlnt.links'), ('stacks of 2 to 6 string links', 'M1_t_stack.links')):
    lines = read(source); open('M1_v.links', 'w').writelines(lines); open('M1_v.out', 'w').writelines(feed(lines, power, 3)); c, good = mu_table('M1_v'); ok &= good and c.get('mu = 4 mod 8', 0) > 20
    text.append('%d %s, mu(1122) not 0 for %d and = 4 mod 8 for %d' % (c.get('mu computed', 0), name, c.get('mu != 0', 0), c.get('mu = 4 mod 8', 0)))
for z in ('M1_v.links', 'M1_v.out', 'M1_t_stack.links'): os.remove(z)
report(ok, 'formula (4), first set of programs: ' + '; '.join(text))
ok = True; text = []
for fam, number in (('pretz', 200), ('alg', 300)):
    z = run('M2_test.py', fam, number, seed); c = ast.literal_eval(z.stdout[z.stdout.index('{'):z.stdout.index('}') + 1]) if z.returncode == 0 else {}
    ok &= z.returncode == 0 and c['COUNTEREXAMPLES'] == c['4 does not divide a_3'] == 0 and c['a_3 = 4 mod 8'] > 5
    text.append('%d %s links, mu(1122) = 4 mod 8 for %d, and not 0 but divisible by 8 for %d' % (c.get('tested', 0), {'pretz': 'pretzel', 'alg': 'algebraic'}[fam], c.get('a_3 = 4 mod 8', 0), c.get('a_3 = 0 mod 8, not 0', 0)))
report(ok, 'formula (4), programs of the independent check: ' + '; '.join(text))

# 12. Proposition 13.1: W is a Laurent polynomial although a Milnor invariant is not 0
import M1_check as M
def burau(w):                                       # reduced Burau matrix at t = -1, three strands
    m = {1: ((1, 1), (0, 1)), 2: ((1, 0), (-1, 1)), -1: ((1, -1), (0, 1)), -2: ((1, 0), (1, 1))}; r = ((1, 0), (0, 1))
    for g in w: r = tuple(tuple(sum(r[i][k] * m[g][k][j] for k in (0, 1)) for j in (0, 1)) for i in (0, 1))
    return r
a, b = [2, 1, 1, 2, 2, 1, 1, 2, 1], [1, -3, -2, 3, 1, -2, -3, 1, 2, 2]; ok = burau([2, 1, 1, 2]) == ((-1, 2), (0, -1)) and burau(a) == ((1, -3), (0, 1))
for n, w, lk, conway, wanted, length in ((3, a, 4, [4, 9, 6, 1], {4: 1, 5: -1, 6: 2, 7: -2, 8: 1, 9: -1, 10: 1}, 2), (4, b, 0, [0, 4, 1, 0], {-2: 1, -1: -2, 0: 3, 1: -3, 2: 3, 3: -2, 4: 2, 5: -1}, 4)):
    d = T.braid(n, w); k = S2_links.Link(d); V = M.jones(d); q = {}
    for e, c in wanted.items(): padd(q, {-4 * e + 2: -c, -4 * e - 2: -c})      # -(s + 1/s) W with t = A^-4
    c = M.conway(d)[:4]; m = k.milnor(4, True)
    ok &= k.mu == 2 and k.lk()[0][1] == lk and V == q and M.tpoly(M.div(V, M.D)) == wanted and c in (conway, [-z for z in conway]) and m is not None and m[0] == length and abs(m[2][1]) == 4
    z = T.W(T.jones(T.brackets([('x', d)])['x'], T.link_data(d)[1]), 2); ok &= z is not None and T.at(z, -1) == sum(c * (-1) ** (e % 2) for e, c in wanted.items())
report(ok, 'Proposition 13.1: two links with 9 and 10 crossings, W is the polynomial in the text (two programs), linking numbers 4 and 0, first non-zero Milnor number of length 2 and 4, Conway polynomials, Burau matrix')

z = run('J_sakuma.py'); rows = z.stdout.splitlines(); whitehead = [l.split('|') for l in rows if l.startswith('Whitehead link, extra')]
ok = z.returncode == 0 and z.stdout == open('J_sakuma.txt').read() and 'link (a): True' in z.stdout and len(whitehead) == 4
for l in whitehead: value = int(l[3].split()[1]); knots = [int(y) for y in l[4].split()[1:]]; ok &= l[2].split() == ['linking', 'number', '0'] and value == knots[0] * knots[1] and '16)]' in l[5]
report(ok, 'Section 13.2, (1): the link (a) and the parallel of the Hopf link have the same Jones polynomial; four parallels of the Whitehead link have linking number 0, mu(1122) = +-16, W a Laurent polynomial and W(-1) = V(-1) V(-1)')
w = {3: 1, 2: -2, 1: 2, 0: -2, -1: 3, -2: -2, -3: 2, -4: -1}      # W of 10n57 as Eisermann prints it; exponents of q^2 = t^(+-1)
moment = [sum(c * e ** j for e, c in w.items()) for j in range(3)]; third = sum(c * e * (e - 1) * (e - 2) for e, c in w.items()) // 6
report(moment == [1, 0, 0] and third == 6 and sum(c * (-1) ** (e % 2) for e, c in w.items()) == -15, 'Section 13.2, (2): W of 10n57 minus 1 is divisible by (t-1)^3, so the linking number is 0, and Q_0(1) = 6/6 = 1, so a_3 = +-4')

z = run('L_concordance.py'); rows = {l.split(' |')[0]: l for l in z.stdout.splitlines() if ' | order ' in l}
ok = z.returncode == 0 and z.stdout == open('L_concordance.txt').read() and 'False' not in z.stdout and z.stdout.count('trace formula agrees True') == 6 and z.stdout.count(': True') == 3 and 'gamma: 1 2 4 3' in z.stdout
for name, mu, nu, order, value in (('M', 3, 1, 2, '(35, 0)'), ("M'", 3, 1, 1, '(96, 0)'), ('M and a split circle', 4, 2, 3, '(0, 35)'), ("M' and a split circle", 4, 2, 2, '(0, 96)'), ('K(1,-8)', 3, 1, 2, '(35, 0)')):
    ok &= '| components %d | nullity %d | order %d |' % (mu, nu, order) in rows[name] and value in rows[name]
report(ok, "Section 13.3: the concordant links M and M' with 3 components and nullity 1 have the orders 2 and 1 (values 35 and 96), by the bracket and by the trace formula; the same with a split circle; V of the mirror image of K(1,-8) is V_M")

for b in binaries: os.remove(b)
print('%s, seed %d, %.0f seconds' % ('ALL CHECKS PASSED' if not failures else '%d CHECKS FAILED' % failures, seed, time.time() - start))
sys.exit(bool(failures))
