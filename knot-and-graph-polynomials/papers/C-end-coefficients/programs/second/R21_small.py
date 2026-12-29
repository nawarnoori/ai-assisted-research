"""All non-separable plane maps with 2..7 edges (= shadows of prime reduced diagrams), all choices of crossing types.
Every non-alternating diagram is simplified with Regina. Printed: those which keep their number of crossings, i.e. candidates for
non-alternating links with a prime minimal diagram of at most 7 crossings. Used for the sentence 'The bound is attained in no other case'."""
import sys, itertools, collections
sys.path.insert(0, '/pylib'); sys.path.insert(0, '/second')
import regina
from R19_lib import *
# a rooted map: rot = tuple of cycles, dart pairs 2i,2i+1, root dart 0 (corner after dart 0)
def shift(rot, k): return [[d + k for d in v] for v in rot]
def faces_from(rot, d):
    nxt = {}
    for v in rot:
        for i, x in enumerate(v): nxt[x] = v[(i + 1) % len(v)]
    out = []; x = d
    while True:
        out.append(x); x = nxt[x ^ 1]
        if x == d: return out
def allmaps(n):
    M = {0: [[[]]]}
    for k in range(1, n + 1):
        L = []
        for i in range(k):
            for a in M[i]:
                for b in M[k - 1 - i]:                      # bridge: new edge 0-1 joins the root corners
                    A = shift(a, 2); B = shift(b, 2 + 2 * i)
                    va = next((v for v in A if 2 in v), []) ; vb = next((v for v in B if 2 + 2 * i in v), [])
                    ra = rotate(va, 2); rb = rotate(vb, 2 + 2 * i)
                    L.append([v for v in A if v and v is not va] + [v for v in B if v and v is not vb] + [[0] + ra, [1] + rb])
        for a in M[k - 1]:                                  # not a bridge: new edge inside the root face
            if k == 1: L.append([[0, 1]]); continue
            A = shift(a, 2); f = corners(A, 2)
            for j in range(len(f) + 1):
                B = [list(v) for v in A]
                v = next(v for v in B if 2 in v); v.insert(v.index(2), 0)      # corner before dart 2
                if j == len(f): v.insert(v.index(0) + 1, 1)   # loop, second way at the root corner
                else:
                    w = next(v for v in B if f[j] in v); w.insert(w.index(f[j]), 1) if f[j] != 2 else w.insert(w.index(0), 1)
                L.append(B)
        M[k] = L
    return M
def rotate(v, d):
    if not v: return []
    i = v.index(d); return v[i:] + v[:i]
def corners(rot, d):
    """darts x such that the corner before x lies in the face which contains the corner before d"""
    prev = {}
    for v in rot:
        for i, x in enumerate(v): prev[x] = v[i - 1]
    out = []; x = d
    while True:
        out.append(x); x = prev[x] ^ 1
        if x == d: return out
def canon(rot, n):
    best = None
    for m in (rot, [v[::-1] for v in rot]):
        nxt = {}
        for v in m:
            for i, x in enumerate(v): nxt[x] = v[(i + 1) % len(v)]
        for d in range(2 * n):
            num = {d: 0, d ^ 1: 1}; order = [d, d ^ 1]; w = []; i = 0
            while i < len(order):
                y = nxt[order[i]]
                if y not in num: num[y] = len(order); order.append(y); num[y ^ 1] = len(order); order.append(y ^ 1)
                w.append(num[y]); i += 1
            w = tuple(w)
            if best is None or w < best: best = w
    return best
def nonseparable(rot, n):
    vert = {d: v for v, l in enumerate(rot) for d in l}; V = len(rot)
    if any(vert[2 * i] == vert[2 * i + 1] for i in range(n)): return False
    for cut in range(V):
        adj = collections.defaultdict(set)
        for i in range(n):
            a, b = vert[2 * i], vert[2 * i + 1]
            if cut not in (a, b): adj[a].add(b); adj[b].add(a)
        rest = [v for v in range(V) if v != cut]
        seen = {rest[0]}; st = [rest[0]]
        while st:
            for y in adj[st.pop()]:
                if y not in seen: seen.add(y); st.append(y)
        if len(seen) < len(rest): return False
    return True
def pd(cr, over):
    """Planar diagram code for Regina: counter-clockwise from the incoming lower strand. over[i]=1 if the strand a-c is the upper one."""
    where = collections.defaultdict(list)
    for i, x in enumerate(cr):
        for j, l in enumerate(x): where[l].append((i, j))
    num = {}; inc = {}; c = 1
    for i in range(len(cr)):
        for j in range(2):
            if (i, j) in inc or (i, j + 2) in inc: continue
            p = (i, j); 
            while p not in inc:
                l = cr[p[0]][p[1]]; num[l] = c; c += 1; inc[p] = 1
                q = (p[0], (p[1] + 2) % 4); inc.setdefault(q, 0)
                o = cr[q[0]][q[1]]; e = [z for z in where[o] if z != q]; p = e[0]
    out = []
    for i, x in enumerate(cr):
        lower = (1, 3) if over[i] else (0, 2)
        s = next(j for j in lower if inc[(i, j)] == 1)
        out.append(tuple(num[x[(s + k) % 4]] for k in range(4)))
    return out
if __name__ == '__main__':
    M = allmaps(7); print('rooted maps', [len(M[k]) for k in range(8)], 'Tutte: 1 2 9 54 378 2916 24057 208494')
    for n in range(2, 8):
        reps = {}
        for r in M[n]:
            if nonseparable(r, n): reps.setdefault(canon(r, n), r)
        tot = bad = 0; keep = collections.Counter(); spans = collections.Counter()
        for r in reps.values():
            for s in itertools.product((0, 1), repeat=n - 1):
                s = (0,) + s
                if len(set(s)) == 1: continue
                cr = medial(r, s); tot += 1
                sp, a, b, B = ends(cr); mu = components(cr)
                # medial: tuple (a,b,c,d) with A-smoothing a-b,c-d; with counter-clockwise order this makes b-d or a-c the upper strand, the same for all crossings
                for ov in (0,):
                    L = regina.Link.fromPD(pd(cr, [ov] * n))
                    assert L.countComponents() == mu and L.size() == n
                    J = L.jones(); js = (J.maxExp() - J.minExp()) // 2 if not J.isZero() else None
                    assert js == sp, (js, sp)
                    L.simplify()
                    if L.size() >= n: L.simplifyExhaustive(2, 1)
                    if L.size() >= n: keep[(n, mu, sp, max(abs(a), abs(b)))] += 1
                if sp == n - 2: spans[(mu, max(abs(a), abs(b)))] += 1
        print('crossings', n, 'maps', len(reps), 'non-alternating diagrams', tot, '| diagrams with span n-2 by (mu, e):', dict(spans), '| not simplified, (n, mu, span, e):', dict(keep), flush=True)
