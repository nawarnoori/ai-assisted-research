"""Direct test of the statements on 3-moves on random pairs of links (Theorem 1.4, Section 7).

For each sample the program draws a random diagram L: a word on n strands, closed like a braid. Half of the
samples contain turn-back letters, so that crossings with anti-parallel strands occur. L' is L with three
half-twists inserted at a random place, and Linf is L with a turn-back inserted there.
The following is checked for each sample with exact integer arithmetic:
  1. the identity V(L') = u1 V(L) + u2 Phi V(Linf) with u1, u2 of the form +-s^j (s = t^(1/2), Phi = t^2 - t + 1);
  2. d(L') = d(L) and d(Linf) >= d(L) - 1, with d from the colourings and again from the value at exp(i pi/3);
  3. V(L) and V(L') lie in J_d and V(Linf) lies in J_(d-1). This is not a theorem for d >= 5; the samples satisfy it;
  4. V(L') - u1 V(L) lies in J_(d+1), and the symbols of L and L' are equal up to sign.

Run: python3 random_pairs.py SAMPLES SEED PROCESSES
The run of the paper is: python3 random_pairs.py 3600 20261225 4 > ../outputs/random_pairs.txt
"""
import sys, random
from multiprocessing import Pool
from temperley_lieb import jones, taylor, weight, symbol, order_k, colour_rank, lm_rank, trace, double

CHEN20 = [-1, 2, -1, 3, 2, -4, 3, 2, -1, 2, -4, 3, 2, -1, 2, -4, 3, 2, -4, 3]
L20 = [1, 2, 1, 3, -4, 3, -2, 1, 3, 2, 4, -3, 2, 1, 4, 3, -2, 3, -4, 3]
T24 = [1, 1, 2, 1, 1, 3, 2, 1, 1, 4, 3, 3, -2, 4, 3, -2, 1, -2, -3, 4, -3, 2, -3, -4]
B2 = double([1, -2] * 3)          # 2-parallel of the Borromean rings, 6 strands, 24 letters
MAXLEN = 44

def shifted(word, k):
    return [g + k if g > 0 else g - k for g in word]

def random_word(rng, n, style):
    """style 'high': only pieces that act trivially on 3-colourings (so d = n - 1 for a braid);
    style 'mixed': also single crossings."""
    w = []
    target = rng.randint(6, 34)
    while len(w) < target:
        r = rng.random()
        i = rng.randint(1, n - 1); s = rng.choice([1, -1])
        if r < 0.12 and n >= 5 and len(w) + 24 <= MAXLEN - 4:
            block = rng.choice([CHEN20, L20, T24, [-g for g in CHEN20]])
            w += shifted(block, rng.randint(0, n - 5))
        elif r < 0.17 and n >= 6 and len(w) + 24 <= MAXLEN - 4:
            w += shifted(B2, rng.randint(0, n - 6))
        elif r < 0.55:
            w += [s * i] * 3
        elif r < 0.75:
            j = rng.randint(1, n - 1); e = rng.choice([1, -1])
            w += [e * j] + [s * i] * 3 + [-e * j]
        elif style == 'mixed':
            w += [s * i]
        else:
            w += [s * i] * 3
    return w[:MAXLEN - 4] if len(w) > MAXLEN - 4 else w

def poly_add(P, Q, shift=0, sign=1):
    R = dict(P)
    for e, c in Q.items():
        R[e + shift] = R.get(e + shift, 0) + sign * c
    return {e: c for e, c in R.items() if c}

def one(args):
    idx, seed = args
    rng = random.Random(seed)
    n = rng.choice([3, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7])
    style = 'high' if (n >= 6 and rng.random() < 0.6) or rng.random() < 0.3 else 'mixed'
    w = random_word(rng, n, style)
    hooks = 0
    if idx % 2 == 1:
        hooks = rng.randint(1, 2)
        for _ in range(hooks):
            w.insert(rng.randint(0, len(w)), ('e', rng.randint(1, n - 1)))
    pos = rng.randint(0, len(w)); i = rng.randint(1, n - 1); eps = rng.choice([1, -1])
    w1 = w[:pos] + [eps * i] * 3 + w[pos:]
    winf = w[:pos] + [('e', i)] + w[pos:]
    exact = False
    c0, V0 = jones(n, w, exact); c1, V1 = jones(n, w1, exact); ci, Vi = jones(n, winf, exact)
    _, wr0, _ = trace(n, w); _, wr1, kinds1 = trace(n, w1); _, wri, _ = trace(n, winf)
    crossing_index = sum(1 for g in w[:pos] if not isinstance(g, tuple))
    kind = kinds1[crossing_index]
    assert kinds1[crossing_index:crossing_index + 3] == [kind] * 3
    # bracket identity: sigma^3 = A^3 + A^-7 t^-2 Phi e and sigma^-3 = A^-3 + A^7 Phi e (t = A^-4); V = (-A^3)^(-writhe) <D>, s = A^-2
    ea1 = 3 * eps - 3 * (wr1 - wr0)            # exponent of A in u1
    eai = -7 * eps - 3 * (wr1 - wri)           # exponent of A in u2, before the factor t^-2 that occurs for eps = +1
    parity_ok = (ea1 % 2 == 0) and (eai % 2 == 0)
    res = dict(idx=idx, n=n, letters=len(w), hooks=hooks, kind=kind, dcomp=c1 - c0, parity_ok=parity_ok)
    d0 = colour_rank(n, w); d1 = colour_rank(n, w1); di = colour_rank(n, winf)
    assert d0 == lm_rank(V0) and d1 == lm_rank(V1) and di == lm_rank(Vi)
    res.update(d=d0, d1=d1, dinf=di)
    if parity_ok:
        j1 = -ea1 // 2; sg1 = (-1) ** ((wr1 - wr0) % 2)
        ji = -eai // 2 - (4 if eps == 1 else 0); sgi = (-1) ** ((wr1 - wri) % 2)
        PhiVi = {}
        for e, c in Vi.items():           # Phi = s^4 - s^2 + 1
            for de, dc in ((4, 1), (2, -1), (0, 1)):
                PhiVi[e + de] = PhiVi.get(e + de, 0) + dc * c
        rhs = poly_add({e + j1: sg1 * c for e, c in V0.items()}, PhiVi, ji, sgi)
        res['identity_ok'] = (rhs == V1)
        D = poly_add(V1, V0, j1, -sg1)
        res['diff_weight'] = weight(taylor(D)[1]) if D else 10 ** 6
    cc0 = taylor(V0)[1]; cc1 = taylor(V1)[1]; cci = taylor(Vi)[1]
    res.update(w0=weight(cc0), w1=weight(cc1), winf=weight(cci), k0=order_k(cc0), k1=order_k(cc1))
    res['sym0'] = symbol(cc0, d0) if res['w0'] >= d0 else None
    res['sym1'] = symbol(cc1, d1) if res['w1'] >= d1 else None
    res['word'] = " ".join(("e%d" % g[1]) if isinstance(g, tuple) else str(g) for g in w)
    res['move'] = (pos, i, eps)
    return res

if __name__ == "__main__":
    N = int(sys.argv[1]); seed = int(sys.argv[2]); procs = int(sys.argv[3])
    with Pool(procs) as pool:
        results = pool.map(one, [(k, seed * 1000003 + k) for k in range(N)], chunksize=8)
    print("samples:", N, " seed:", seed)
    bad = []
    from collections import Counter
    tab = Counter(); kinds = Counter(); symtab = Counter(); kchange = Counter()
    for r in results:
        d = r['d']
        ok_parity = r['parity_ok']
        ok_identity = r.get('identity_ok', False)
        ok_d = (r['d1'] == d) and (r['dinf'] >= d - 1)
        ok_member = (r['w0'] >= d) and (r['w1'] >= d) and (r['winf'] >= r['dinf'])
        ok_inf = r['winf'] >= d - 1
        ok_diff = r.get('diff_weight', -1) >= d + 1
        ok_sym = r['sym0'] is not None and r['sym0'] == r['sym1']
        tab[(d, r['dinf'] - d, r['kind'], 'yes' if ok_diff and ok_sym else 'NO')] += 1
        kinds[(r['kind'], r['dcomp'], r['hooks'] > 0)] += 1
        symtab[(d, r['sym0'])] += 1
        if r['k0'] != r['k1']:
            kchange[(d, r['k0'] > d)] += 1
        if not (ok_parity and ok_identity and ok_d and ok_member and ok_inf and ok_diff and ok_sym):
            bad.append((r, dict(parity=ok_parity, identity=ok_identity, d=ok_d, member=ok_member, inf=ok_inf, diff=ok_diff, sym=ok_sym)))
    print("\nby (d, d(Linf) - d, orientation of the twisted strands, V(L') = +-s^j V(L) modulo J_(d+1) and equal symbols): count")
    for key in sorted(tab):
        print("  ", key, tab[key])
    print("\nby (orientation, change in the number of components, diagram has turn-backs): count")
    for key in sorted(kinds):
        print("  ", key, kinds[key])
    print("\nby (d, symbol of L): count")
    for key in sorted(symtab, key=str):
        print("  ", key, symtab[key])
    print("\npairs in which k changed, by (d, k(L) > d): count")
    for key in sorted(kchange):
        print("  ", key, kchange[key])
    print("\nsamples in which some check failed:", len(bad))
    for r, flags in bad[:40]:
        print("  ", flags, {k: r[k] for k in ('idx', 'n', 'd', 'd1', 'dinf', 'w0', 'w1', 'winf', 'kind', 'sym0', 'sym1', 'word', 'move')})
