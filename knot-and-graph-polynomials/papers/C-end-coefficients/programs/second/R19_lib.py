"""Own tools for report R19: bracket, components and state circles of a diagram.
A crossing is a tuple (a,b,c,d) of arc labels in cyclic order. Its A-smoothing joins a-b and c-d, its B-smoothing b-c and d-a.
The strands go straight through: a-c and b-d."""
import itertools

def join(m, p, q):
    """adds an arc p-q to the matching m (dict), returns the number of closed circles made"""
    if p == q: return 1
    x = m.pop(p, None)
    if x == q: del m[q]; return 1
    if x is None: x = p
    y = m.pop(q, None)
    if y is None: y = q
    m[x] = y; m[y] = x
    return 0

def bracket(cr):
    """dict exponent of A -> coefficient, with <circle> = 1"""
    n = len(cr)
    if n == 0: return {0: 1}
    K = max(40, n + 24); off = 4 * n + 12              # digits of K bits; exponent e is digit e+off
    left = set(range(n)); open_ = set(); states = {(): 1 << (K * off)}
    first = True
    while left:
        i = max(left, key=lambda j: (sum(x in open_ for x in cr[j]) + (len(set(cr[j])) < 4), -j))
        left.remove(i); a, b, c, d = cr[i]
        for x in cr[i]: open_ ^= {x}
        new = {}
        for st, pol in states.items():
            for sh, p in ((1, ((a, b), (c, d))), (-1, ((b, c), (d, a)))):
                m = {}
                for x, y in st: m[x] = y; m[y] = x
                loops = join(m, *p[0]) + join(m, *p[1])
                q = pol << K if sh == 1 else pol >> K
                for _ in range(loops): q = -(q << (2 * K)) - (q >> (2 * K))
                key = tuple(sorted((x, y) for x, y in m.items() if x < y))
                new[key] = new.get(key, 0) + q
        states = new
    v = states.pop(()); assert not states
    out = {}; e = -off; half = 1 << (K - 1); mask = (1 << K) - 1
    while v:
        t = v & mask
        if t >= half: t -= 1 << K
        if t: out[e] = t
        v = (v - t) >> K; e += 1
    # every state has at least one circle, so divide by delta = -A^2-A^-2
    res = {}; work = dict(out)
    while work:
        h = max(work); c = work.pop(h); res[h - 2] = -c
        k = h - 4; work[k] = work.get(k, 0) - c
        if work[k] == 0: del work[k]
    return res

def circles(cr, pairs):
    m = {}; k = 0
    for x in cr:
        for i, j in pairs: k += join(m, x[i], x[j])
    assert not m
    return k
def sA(cr): return circles(cr, ((0, 1), (2, 3)))
def sB(cr): return circles(cr, ((1, 2), (3, 0)))
def components(cr): return circles(cr, ((0, 2), (1, 3)))
def connected(cr):
    at = {}
    for i, x in enumerate(cr):
        for l in x: at.setdefault(l, []).append(i)
    seen = {0}; st = [0]
    while st:
        for l in cr[st.pop()]:
            for j in at[l]:
                if j not in seen: seen.add(j); st.append(j)
    return len(seen) == len(cr)
def genus2(cr): return len(cr) + 2 - sA(cr) - sB(cr)      # twice the genus of a connected diagram
def ends(cr):
    B = bracket(cr); lo, hi = min(B), max(B); assert (hi - lo) % 4 == 0
    return (hi - lo) // 4, B[hi], B[lo], B

# ---------- diagrams from plane maps: darts 0..2n-1, edge i has darts 2i, 2i+1; rot: list of cyclic lists of darts
def medial(rot, sign):
    """sign[i]=1: the A-smoothing deletes edge i, sign[i]=0: it contracts it. Arc label = dart d for the corner between d and the next."""
    prev = {}
    for v in rot:
        for i, d in enumerate(v): prev[d] = v[i - 1]
    cr = []
    for i in range(len(sign)):
        h, k = 2 * i, 2 * i + 1
        NE, NW, SW, SE = prev[k], h, prev[h], k
        cr.append((NE, NW, SW, SE) if sign[i] == 0 else (NW, SW, SE, NE))
    return cr
def laplacian_nullity(rot):
    vert = {d: v for v, l in enumerate(rot) for d in l}; n = len(rot); rows = [0] * n
    for i in range(sum(map(len, rot)) // 2):
        u, v = vert[2 * i], vert[2 * i + 1]
        if u != v: rows[u] ^= (1 << u) | (1 << v); rows[v] ^= (1 << u) | (1 << v)
    r = 0
    for b in range(n):
        p = next((j for j in range(r, n) if rows[j] >> b & 1), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for j in range(n):
            if j != r and rows[j] >> b & 1: rows[j] ^= rows[r]
        r += 1
    return n - r
class Net:
    """two-terminal plane networks; the terminals are the lists s and t of darts"""
    def __init__(self): self.sign = []; self.inner = []
    def edge(self, sg):
        i = len(self.sign); self.sign.append(sg); return [2 * i], [2 * i + 1]
    def par(self, *xs):
        s, t = [], []
        for x in xs: s = x[0] + s; t = t + x[1]
        return s, t
    def ser(self, *xs):
        x = xs[0]
        for y in xs[1:]: self.inner.append(y[0] + x[1]); x = (x[0], y[1])
        return x
    def close(self, x): return medial(self.inner + [x[0], x[1]], self.sign), self.inner + [x[0], x[1]]
