"""Referee's second generator, from random braids.
wh:   Whitehead doubles (any framing) of both components of a random 2-component closed braid:
      the components bound genus-1 surfaces in disjoint solid tori, so a boundary link.
whm:  the same, then nothing else, but components of a link with 3 components.
bing: Bing double of a knot (closed braid), framing 0, so (M) holds.
bingt: Bing double with framing 1 or 2 (then (M) fails).
braid: random closed braids with 2 or 3 components, linking numbers 0 ((M) usually fails).
Usage: T2_gen2.py <family> <seed> <count> <max crossings>"""
import random, sys
fam, seed, count, maxcr = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rnd = random.Random(f"{fam}-{seed}")
def comps(n, w):
    perm = list(range(n))
    lk = {}
    for g, s in w:
        a, b = perm[g], perm[g+1]
        lk[(a, b)] = lk.get((a, b), 0) + s
        perm[g], perm[g+1] = b, a
    # strand starting at i ends at position perm.index(i)
    end = {perm[p]: p for p in range(n)}
    c = [-1]*n; k = 0
    for i in range(n):
        if c[i] < 0:
            j = i
            while c[j] < 0: c[j] = k; j = end[j]
            k += 1
    L = {}
    for (a, b), v in lk.items():
        key = tuple(sorted((c[a], c[b]))); L[key] = L.get(key, 0) + v
    return k, c, L
clasp = lambda p, s: [f"u{p+2}", f"{s}{p+1}", f"{s}{p+1}", f"n{p}"]
def doubled(n, w, ins):
    """2-cable of the closed braid; ins: list of event lists for doubled strands at the bottom."""
    ev = [f"u{i}" for i in range(2*n)]
    for e in ins: ev += e
    for g, s in w:
        c = 'p' if s > 0 else 'm'; q = 2*g
        ev += [f"{c}{q+1}", f"{c}{q}", f"{c}{q+2}", f"{c}{q+1}"]
    return ev + [f"n{i}" for i in reversed(range(2*n))]
made = tries = 0; seen = set()
while made < count:
    tries += 1
    n = rnd.choice([2, 3, 3, 3]) if fam != 'braid' else rnd.choice([3, 4, 5])
    if fam in('wh', 'whm'): n = rnd.choice([2, 3, 3, 4] if fam == 'wh' else [3, 4])
    ln = rnd.randint(2, 12) if fam != 'braid' else rnd.randint(6, 18)
    w = [(rnd.randrange(n-1), rnd.choice([1, -1])) for _ in range(ln)]
    k, c, L = comps(n, w)
    if fam in ('wh', 'whm'):
        if k != (2 if fam == 'wh' else 3): continue
        ins = [clasp(2*c.index(i), rnd.choice('pm')) for i in range(k)]
        for i in range(k):
            f = -L.get((i, i), 0) + rnd.choice([0, 0, 1, -1])
            ins.append([('p' if f > 0 else 'm') + str(2*c.index(i))]*(2*abs(f)))
        ev = doubled(n, w, ins)
    elif fam in ('bing', 'bingt'):
        if k != 1: continue
        f = -L.get((0, 0), 0) + (0 if fam == 'bing' else rnd.choice([1, -1, 2]))
        s = rnd.choice('pm')
        ins = [clasp(0, 'p'), [('p' if f > 0 else 'm') + '0']*(2*abs(f)), clasp(0, 'm')]
        ev = doubled(n, w, ins)
    else:
        if k not in (2, 3) or any(v for (a, b), v in L.items() if a != b): continue
        ev = [f"u{i}" for i in range(n)] + [('p' if s > 0 else 'm') + str(g) for g, s in w] + [f"n{i}" for i in reversed(range(n))]
    if sum(e[0] in 'pm' for e in ev) > maxcr or ' '.join(ev) in seen: continue
    seen.add(' '.join(ev)); made += 1; print(f"{fam}{seed}_{made}:" + ' '.join(ev))
