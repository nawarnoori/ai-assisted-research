# J_periodic.py and J_tangles.py in the same folder use this: a referee's own programs for the Kauffman bracket and the Jones polynomial. How to run the programs: see README.md of the paper folder.
"""Referee J: own bracket and Jones code. A diagram is (crossings, loops): each crossing is a tuple
(a,b,c,d) of arc labels in cyclic order starting at an end of the lower strand; every label occurs twice.
A polynomial is a dict exponent -> coefficient. Bracket exponents are powers of A; V uses powers of t = A^-4."""
B = 80                                   # bits per digit when a polynomial in x = A^2 is packed in an integer
def unpack(n, low):
    out = {}; k = low; M = (1 << B) - 1; H = 1 << (B-1)
    while n:
        d = n & M
        if d >= H: d -= 1 << B
        if d: out[k] = d
        n = (n - d) >> B; k += 1
    return out
def bracket(diagram):
    cr, loops = diagram
    todo = list(range(len(cr))); front = set(); order = []
    while todo:                          # next crossing: the one that leaves the smallest frontier
        best = min(todo, key=lambda i: (len(front ^ {x for x in cr[i] if cr[i].count(x) == 1}), i))
        todo.remove(best); order.append(best); front ^= {x for x in cr[best] if cr[best].count(x) == 1}
    off = len(cr) + loops + 3            # enough room for all divisions by x
    states = {(): 1 << (B*off)}
    def loop(v): return -((v << B) + (v >> B))
    def join(m, pairs, v):
        m = dict(m)
        for p, q in pairs:               # glue in an arc p-q; an end already open is closed off
            if p == q: v = loop(v); continue
            pp = m.pop(p, None)
            if pp is not None and pp == q: m.pop(q); v = loop(v); continue
            if pp is None: pp = p
            qq = m.pop(q, None)
            if qq is None: qq = q
            m[pp] = qq; m[qq] = pp
        return tuple(sorted(m.items())), v
    for i in order:
        a, b, c, d = cr[i]; new = {}
        for m, v in states.items():
            for pairs, w in ((((a, d), (b, c)), v << B), (((a, b), (c, d)), v)):      # A-smoothing pairs a-d, b-c
                k, u = join(m, pairs, w)
                new[k] = new.get(k, 0) + u
        states = new
    assert list(states) == [()]
    v = states[()]
    for _ in range(loops): v = loop(v)
    p = unpack(v, -off)                  # powers of x = A^2, still times (-A^2-A^-2) and A^-c outstanding
    q = {2*k - len(cr): c for k, c in p.items()}
    out = {}                             # divide by delta = -A^2 - A^-2
    while q:
        k = max(q); c = q.pop(k); out[k-2] = -c
        r = q.get(k-4, 0) - c
        if r: q[k-4] = r
        else: q.pop(k-4, None)
    return out
def writhe(cr):
    """(number of components among arcs, writhe) by following the strands."""
    ends = {}
    for i, x in enumerate(cr):
        for j, a in enumerate(x): ends.setdefault(a, []).append((i, j))
    direction = {}; comps = 0
    for i in range(len(cr)):
        for j in (0, 1):
            if (i, j) in direction: continue
            comps += 1; ci, cj = i, j    # enter crossing ci at slot cj
            while (ci, cj % 2) not in direction:
                direction[(ci, cj % 2)] = cj
                o = (cj+2) % 4; e = ends[cr[ci][o]]
                n = e[1] if e[0] == (ci, o) else e[0]
                ci, cj = n
    w = 0
    for i in range(len(cr)):
        u, o = direction[(i, 0)], direction[(i, 1)]          # u=0: a->c ; o=1: b->d
        w += 1 if (u == 0) == (o == 1) else -1    # slots are read clockwise, so b->d is positive
    return comps, w
def jones(diagram):
    cr, loops = diagram; comps, w = writhe(cr)
    assert comps + loops == 1, "not a knot"
    return from_bracket(bracket(diagram), w)
def from_bracket(b, w):
    out = {}
    for k, c in b.items():
        e = k - 3*w; assert e % 4 == 0
        out[-e//4] = c*(-1)**(w % 2)
    return out
def add(p, q, f=1, s=0):
    r = dict(p)
    for k, c in q.items():
        v = r.get(k+s, 0) + f*c
        if v: r[k+s] = v
        else: r.pop(k+s, None)
    return r
def mul(p, q):
    r = {}
    for i, a in p.items():
        for j, b in q.items(): r[i+j] = r.get(i+j, 0) + a*b
    return {k: c for k, c in r.items() if c}
def mod(p, m): return {k: c % m for k, c in p.items() if c % m}
def mirror(p): return {-k: c for k, c in p.items()}
def load(path):
    out = {}
    for l in open(path):
        n, dt, code = l.rstrip("\n").split("|"); v = list(map(int, code.split()))
        out[n] = (dt, ([tuple(v[i:i+4]) for i in range(0, len(v), 4)], 0))
    return out
ONE = {0: 1}
# ---- tangles: corners in cyclic order NW, SW, SE, NE; [0] joins NW-NE and SW-SE; a crossing is A[0] + A^-1[inf]
def with_tangle(diagram, c, word):
    """Replace crossing c by the tangle of `word`, a list of (side, n), side 'H' = right, 'U' = bottom, starting from [0]."""
    cr, loops = diagram; parent = {}; fresh = [10**6]
    def find(x):
        while parent.get(x, x) != x: x = parent[x]
        return x
    def merge(x, y):
        nonlocal loops
        x, y = find(x), find(y)
        if x == y: loops += 1
        else: parent[x] = y
    def new(): fresh[0] += 1; return fresh[0]
    outer = cr[c]; rest = [x for i, x in enumerate(cr) if i != c]
    o = {k: new() for k in range(4)}; e = new(), new()
    corner = [e[0], e[1], e[1], e[0]]               # NW SW SE NE as arc labels; each label has two ends
    for side, n in word:
        for _ in range(abs(n)):
            if side == 'H':                          # new crossing: its NW, SW are the old NE, SE
                x = [corner[3], corner[2], new(), new()]; corner = [corner[0], corner[1], x[2], x[3]]
            else:                                    # its NW, NE are the old SW, SE
                x = [corner[1], new(), new(), corner[2]]; corner = [corner[0], x[1], x[2], corner[3]]
            rest.append(tuple(x) if n > 0 else (x[1], x[2], x[3], x[0]))
    # the original crossing (a,b,c,d) has A-smoothing a-d, b-c, so its corners are NW=a, SW=b, SE=c, NE=d
    # outer arcs may repeat (a kink); each corner end is merged with one outer end
    for k in range(4): merge(corner[k], outer[k])
    return ([tuple(find(a) for a in x) for x in rest], loops)
