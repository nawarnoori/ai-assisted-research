"""Referee's own link generator. Discs lie in a row; bands start at their lower edges.
H bands (interlaced pairs) give each disc a handle: disjoint surfaces, so a boundary link.
F bands join different discs and may pass through discs and bands (ribbon singularities).
Only F bands: a ribbon link. H and F bands: a fusion of a boundary link. All satisfy (M).
Usage: T2_gen.py <family> <seed> <count> <max crossings>"""
import random, sys
fam, seed, count, maxcr = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rnd = random.Random(f"{fam}-{seed}")

def make(genus, joins, steps, twist):
    ev, items = [], []
    r = len(genus)
    feet = [[] for _ in range(r)]
    for i, g in enumerate(genus):
        for h in range(g):
            a, b = ('H', (i, h, 0)), ('H', (i, h, 1))
            feet[i] += [a, b, a, b]
    for k, (i, j) in enumerate(joins):
        for d in (i, j):
            feet[d].insert(rnd.randint(0, len(feet[d])), ('F', k))
    for i in range(r):
        items += [('c', i)] + feet[i] + [('c', i)]
    w = lambda it: 1 if it[0] == 'c' else 2
    n = sum(map(w, items))
    ev += [f"u{p}" for p in range(0, n, 2)]
    cr = 0
    def swap(k):
        nonlocal cr
        a, b = items[k], items[k+1]
        p = sum(map(w, items[:k])); wa, wb = w(a), w(b)
        # over[x][y] is True if strand x of a is over strand y of b
        if a[0] == 'F' or b[0] == 'F':
            afree = a[0] == 'F' and (b[0] != 'F' or rnd.random() < .5)
            if afree:
                e = [rnd.random() < .5 for _ in range(wb)]
                over = [e[:] for _ in range(wa)]
            else:
                e = [rnd.random() < .5 for _ in range(wa)]
                over = [[e[x]]*wb for x in range(wa)]
        elif a[0] == 'c': over = [[False]*wb]
        elif b[0] == 'c': over = [[True] for _ in range(wa)]
        else:
            t = rnd.random() < .5
            over = [[t]*wb for _ in range(wa)]
        for x in reversed(range(wa)):
            for y in range(wb):
                ev.append(('p' if over[x][y] else 'm') + str(p + x + y)); cr += 1
        items[k], items[k+1] = b, a
    def tw(k):
        nonlocal cr
        p = sum(map(w, items[:k])); s = rnd.choice('pm')
        for _ in range(2*rnd.choice([1, 1, 2])): ev.append(s + str(p)); cr += 1
    for _ in range(steps):
        if rnd.random() < twist:
            ks = [k for k in range(len(items)) if items[k][0] != 'c']
            if ks: tw(rnd.choice(ks))
        ks = [k for k in range(len(items)-1) if not (items[k][0] == 'c' == items[k+1][0])]
        if not ks: break
        swap(rnd.choice(ks))
    order = {}
    for i in range(r): order[('c', i)] = i
    bands = []
    for it in items:
        if it[0] != 'c' and it not in bands: bands.append(it)
    for i, b in enumerate(bands): order[b] = r + i
    done = False
    while not done:
        done = True
        for k in range(len(items)-1):
            if order[items[k]] > order[items[k+1]]:
                swap(k); done = False
    pos = n
    for b in reversed(bands):
        pos -= 4; ev += [f"n{pos+1}", f"n{pos}"]
    for i in range(r):
        pos -= 2; ev.append(f"n{pos}")
    return ev, cr

made = tries = 0
while made < count:
    tries += 1
    if fam == 'bdry':      # boundary links with two components
        g, joins = [1, 1], []
    elif fam == 'bdry3':
        g, joins = [1, 1, 1], []
    elif fam == 'rib2':
        r = rnd.choice([3, 3, 4]); g = [0]*r
        joins = [(i, rnd.choice([j for j in range(r) if j % 2 == i % 2 and j < i])) for i in range(2, r)]
    elif fam == 'rib3':
        r = rnd.choice([4, 5]); g = [0]*r
        joins = [(i, rnd.choice([j for j in range(r) if j % 3 == i % 3 and j < i])) for i in range(3, r)]
    elif fam == 'fus2':    # fusion of a boundary link, two components
        g = [0, 0, 0]
        for i in rnd.sample(range(3), rnd.choice([1, 1, 2])): g[i] = 1
        joins = [(0, 2)]
    elif fam == 'fus3':
        g = [0]*4
        for i in rnd.sample(range(4), rnd.choice([1, 1, 2])): g[i] = 1
        joins = [(0, 3)]
    ev, cr = make(g, joins, rnd.randint(2, 10), rnd.choice([0, .3, .6]))
    if cr <= maxcr:
        made += 1; print(f"{fam}{seed}_{made}:" + ' '.join(ev))
print(f"tries {tries}", file=sys.stderr)
