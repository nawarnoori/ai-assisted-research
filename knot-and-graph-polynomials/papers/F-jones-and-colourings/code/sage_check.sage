# Second opinion by SageMath on all named braid words of the paper (Section 7).
# Run it in SageMath from a folder that holds this file and data/named_words.txt: sage sage_check.sage
# With WORDS_MODE unset both computations are made; WORDS_MODE=braid skips the slower HOMFLY polynomial.
# For each braid word in named_words.txt it prints: the first homology of the double branched
# cover (Smith form of Burau(-1) - 1), d, and the Jones polynomial computed in two ways inside SageMath:
#   (1) Braid.jones_polynomial (SageMath's Temperley-Lieb code),
#   (2) Link.homfly_polynomial (the separate C library libhomfly), specialised to the Jones polynomial.
# Then the coefficients c_j in powers of x = t + 1, k and the level.
import sys, signal, os
MODE = os.environ.get('WORDS_MODE', 'both')   # 'braid', 'homfly' or 'both'
def v3(a):
    a = ZZ(a)
    return 99 if a == 0 else a.valuation(3)
R.<s> = LaurentPolynomialRing(ZZ)
S.<x> = PolynomialRing(ZZ)
class TimeOut(Exception): pass
def handler(signum, frame): raise TimeOut()
signal.signal(signal.SIGALRM, handler)

def expand(V):
    # V is a Laurent polynomial in s = sqrt(t); returns the c_j of s^(-m) V in powers of x = t + 1
    D = V.dict()
    e0 = min(D)
    assert all((e - e0) % 2 == 0 for e in D)
    W = [0] * ((max(D) - e0) // 2 + 1)
    for e, c in D.items(): W[(e - e0) // 2] = ZZ(c)
    return S(W)(x - 1).list(), e0

for line in open('named_words.txt'):
    parts = line.split()
    if not parts or parts[0].startswith('#'): continue
    name, n, word = parts[0], int(parts[1]), [int(z) for z in parts[2:]]
    B = BraidGroup(n)
    b = B(word)
    comps = len(b.permutation().cycle_tuples(singletons=True))
    bm = b.burau_matrix()
    Mz = matrix(ZZ, n, n, [ZZ(e(-1)) for e in bm.list()]) - identity_matrix(ZZ, n)
    divs = [e for e in Mz.elementary_divisors()]
    # the unreduced matrix always has one extra zero; remove it
    zeros = sum(1 for e in divs if e == 0) - 1
    tors = [e for e in divs if e not in (0, 1)]
    d = zeros + sum(1 for e in tors if e % 3 == 0)
    print(name, '| strands', n, '| crossings', len(word), '| components', comps, '| H_1 of the double cover: Z^%d + torsion %s' % (zeros, tors), '| d', d)
    sys.stdout.flush()
    # (1) Braid.jones_polynomial; SageMath returns a polynomial in A with t = A^4 for skein_normalization
    J = b.jones_polynomial(skein_normalization=True)
    V1 = R({ZZ(e) // 2: ZZ(c) for e, c in J.dict().items()})   # A^2 = s^(-1) or s, up to mirror image: use A^2 -> s
    c1, e1 = expand(V1)
    k = min(j for j, a in enumerate(c1) if a % 3 != 0)
    level = min(j + 2 * v3(a) for j, a in enumerate(c1))
    print('   (1) braid code : lowest power of s', e1, '| c_0..c_8 =', c1[:9], '| k', k, '| level', level, '| VIOLATION' if level < d else '| ok')
    red = {j: a % 3 for j, a in enumerate([V1.dict().get(e1 + 2*j, 0) for j in range((max(V1.dict()) - e1)//2 + 1)]) if a % 3 != 0}
    if comps == 1: print('       modulo 3: lowest power of t', e1 // 2 + min(red), ' coefficients', ''.join(str(red.get(j, 0)) for j in range(min(red), max(red) + 1)))
    print('       V(1) =', V1(1), '  coefficients of s^(-e0) V in powers of t:', [V1.dict().get(e1 + 2 * j, 0) for j in range((max(V1.dict()) - e1) // 2 + 1)])
    sys.stdout.flush()
    if MODE == 'braid': continue
    # (2) HOMFLY polynomial from libhomfly, normalisation vz: P(L+)/v - v P(L-) = z P(L0)
    try:
        signal.alarm(600)
        Pl = Link(b).homfly_polynomial(normalization='vz')
        signal.alarm(0)
        # for a link the polynomial has negative powers of z; clear them with (s - 1/s)^K
        K = max(0, -min(ZZ(ez) for (ev, ez) in Pl.dict()))
        V2K = R(0)
        for (ev, ez), co in Pl.dict().items():
            V2K += ZZ(co) * s^(2 * ZZ(ev)) * (s - s^-1)^(ZZ(ez) + K)
        # Link(b) forgets a strand that no letter touches; such a strand is a split unknot and gives the factor -(s + 1/s)
        used = set(abs(g) for g in word) | set(abs(g) + 1 for g in word)
        V2K *= (-(s + s^-1))^(n - len(used))
        same = (V2K == V1 * (s - s^-1)^K) or (V2K == V1(s^-1) * (s - s^-1)^K)
        print('   (2) libhomfly  : Jones polynomial from the HOMFLY polynomial equal to (1) or to its mirror image:', same)
    except TimeOut:
        print('   (2) libhomfly  : no answer within 600 seconds')
    except Exception as ex:
        signal.alarm(0)
        print('   (2) libhomfly  : failed:', repr(ex)[:200])
    sys.stdout.flush()
