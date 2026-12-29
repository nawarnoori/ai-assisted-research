import sys, csv, re, random
from R19_lib import *
# brute-force state sum against the contraction, and the trefoil / Hopf link
def brute(cr):
    from collections import Counter
    P = Counter()
    for bits in itertools.product((0, 1), repeat=len(cr)):
        m = {}; k = 0
        for x, s in zip(cr, bits):
            for i, j in (((0, 1), (2, 3)) if s == 0 else ((1, 2), (3, 0))): k += join(m, x[i], x[j])
        t = {len(cr) - 2 * sum(bits): 1}
        for _ in range(k - 1):
            u = Counter()
            for e, c in t.items(): u[e + 2] -= c; u[e - 2] -= c
            t = u
        for e, c in t.items(): P[e] += c
    return {e: c for e, c in P.items() if c}
random.seed(1); bad = 0
for _ in range(400):
    N = Net(); xs = []
    for _ in range(random.randint(2, 4)):
        k = random.randint(1, 3); e = [N.edge(random.randint(0, 1)) for _ in range(k)]
        xs.append(N.ser(*e) if random.random() < .5 else N.par(*e))
    x = N.par(*xs) if random.random() < .7 else N.ser(*xs)
    cr, rot = N.close(x)
    bad += brute(cr) != bracket(cr); bad += components(cr) != laplacian_nullity(rot)
print("400 random small diagrams: contraction against the full state sum, and number of components = nullity of Laplacian mod 2; failures:", bad)
