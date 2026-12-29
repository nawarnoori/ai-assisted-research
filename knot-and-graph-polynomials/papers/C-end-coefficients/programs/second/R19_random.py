"""Result 9 on random connected diagrams with c(D) - span V = 2 and 1 to 5 components (composite ones included)."""
import random, sys, collections, time
from R19_lib import *
seed, target, limit = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); random.seed(seed)
class Map:
    def __init__(self): self.v = [[0], [1]]; self.n = 1
    def next_in_face(self, d):                   # corner after dart d at its vertex; follow the face
        pass
    def corners(self):
        """faces as lists of corners; a corner is (vertex, dart d), the place directly after d"""
        nxt = {}; at = {}
        for i, l in enumerate(self.v):
            for j, d in enumerate(l): nxt[d] = l[(j + 1) % len(l)]; at[d] = i
        # the corner after d is bounded by the dart n = nxt[d]; go along n to its other end n^1; the corner on the same side there lies before n^1 or after it
        prev = {b: a for a, b in nxt.items()}; seen = set(); faces = []
        for d in nxt:
            if d in seen: continue
            f = []; x = d
            while x not in seen: seen.add(x); f.append((at[x], x)); x = prev[nxt[x] ^ 1] if False else nxt[x] ^ 1
            faces.append(f)
        return faces
    def insert(self, corner, dart):
        i, d = corner; l = self.v[i]; l.insert(l.index(d) + 1, dart)
    def chord(self, x, y):
        a, b = 2 * self.n, 2 * self.n + 1; self.n += 1
        self.insert(x, a); self.insert(y, b)
    def subdivide(self, e):                      # a new point on edge e
        a, b = 2 * self.n, 2 * self.n + 1; self.n += 1
        for l in self.v:
            if 2 * e + 1 in l: l[l.index(2 * e + 1)] = b; break
        self.v.append([2 * e + 1, a])
    def genus_ok(self): return len(self.v) - self.n + len(self.corners()) == 2
def generic(n):
    M = Map()
    while M.n < n:
        if random.random() < .45: M.subdivide(random.randrange(M.n))
        else:
            f = random.choice([f for f in M.corners()]); x, y = random.choice(f), random.choice(f)
            if x[0] != y[0]: M.chord(x, y)
    return M.v, M.n
def structured():
    N = Net(); xs = [N.edge(0)]; k = random.randint(2, 6)
    for _ in range(k):
        r = random.random(); E = N.edge
        if r < .5: xs.append(N.ser(E(0), E(0)))
        elif r < .65: xs.append(N.ser(E(0), N.par(E(0), E(0))))
        elif r < .8: xs.append(N.ser(N.par(E(0), E(0)), E(0)))
        elif r < .9: xs.append(N.ser(E(0), N.par(E(0), N.ser(E(0), E(0)))))
        else: xs.append(N.ser(E(0), E(0), E(0)))
    s, t = N.par(*xs); v = N.inner + [s, t]; M = Map(); M.v = v; M.n = len(N.sign)
    for _ in range(random.randint(0, 3)):        # extra edges, also between the interior points
        f = random.choice(M.corners()); x, y = random.choice(f), random.choice(f)
        if x[0] != y[0]: M.chord(x, y)
    for _ in range(random.randint(0, 2)): M.subdivide(random.randrange(M.n))
    return M.v, M.n
start = time.time(); per = collections.Counter(); best = {}; tried = bad = other = eq = comp = two = 0; assert Map().genus_ok()
genera = collections.Counter(); distinct = set()
while time.time() - start < limit and (sum(per.values()) < target or min(per[m] for m in range(1, 6)) < target // 25):
    st = random.random() < .6
    rot, n = structured() if st else generic(random.randint(7, 13))
    if not 5 <= n <= 17: continue
    sign = [0] * n; flips = [0] if st and random.random() < .5 else random.sample(range(n), random.choice((1, 1, 2, 3)))
    for i in flips: sign[i] = 1
    tried += 1
    cr = medial(rot, sign); mu = components(cr)
    if mu > 5: continue
    if tried % 50 == 0:
        T = Map(); T.v = rot; T.n = n; assert T.genus_ok() and mu == laplacian_nullity(rot) and connected(cr)
    span, hi, lo, B = ends(cr)
    if n - span != 2: continue
    e, s = max(abs(hi), abs(lo)), min(abs(hi), abs(lo)); per[mu] += 1; genera[genus2(cr) // 2] += 1
    distinct.add((n, mu, tuple(B[k] for k in sorted(B))))
    b1, b2 = (n + mu - 3) // 3, (n - 2) // 2
    if e > min(b1, b2): bad += 1; print("EXCEPTION", n, mu, e, cr)
    if s != 1: other += 1
    if e == min(b1, b2) and e > 1: eq += 1; best[mu, n] = e
print(f"seed {seed}: tried {tried}; diagrams with c - span = 2: {sum(per.values())}, by components {dict(sorted(per.items()))}, by genus {dict(genera)}; different (c, mu, polynomial): {len(distinct)}")
print("exceptions to the bound:", bad, "; smaller end not 1:", other, "; bound attained with e >= 2:", eq, "at (mu, c):", sorted(best))
