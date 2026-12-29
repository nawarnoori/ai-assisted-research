# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""python3 F_parallel.py DUMP   Test of Lemma 2.11 of arXiv 2404.03463v3 with the second referee's own code.
For a drawing D and its n-fold parallel E: the coefficient of A^(c+2 s_A-2) in the true bracket (no state formula used)."""
import sys, collections
def bracket(pd):                       # crossing = 4 labels in cyclic order, A opening joins slots (0,1),(2,3)
    todo = list(range(len(pd))); st = {(): {0: 1}}; open_ = set()
    while todo:
        i = max(todo, key=lambda j: len(open_ & set(pd[j]))); todo.remove(i); new = {}
        for key, p in st.items():
            for w, prs in ((1, ((0, 1), (2, 3))), (-1, ((1, 2), (3, 0)))):
                segs = [list(x) for x in key] + [[pd[i][a], pd[i][b]] for a, b in prs]; loops = 0
                for lab in set(pd[i]):  # glue the two segment ends that carry the same label
                    at = [k for k, s in enumerate(segs) for e in s if e == lab]
                    if len(at) < 2: continue
                    if at[0] == at[1]: loops += 1; segs.pop(at[0]); continue
                    a, b = segs[at[0]], segs[at[1]]; a.remove(lab); b.remove(lab)
                    segs = [s for k, s in enumerate(segs) if k not in at] + [a + b]
                q = {e + w: c for e, c in p.items()}
                for _ in range(loops):
                    r = collections.defaultdict(int)
                    for e, c in q.items(): r[e + 2] -= c; r[e - 2] -= c
                    q = r
                t = new.setdefault(tuple(sorted(tuple(sorted(s)) for s in segs)), collections.defaultdict(int))
                for e, c in q.items(): t[e] += c
        st = new; open_ ^= set(pd[i])
        open_ = {x for k in st for s in k for x in s}
    p = {e: c for e, c in st[()].items() if c}; out = {}
    while p:                            # divide by -A^2-A^-2
        e = max(p); c = p[e]; out[e - 2] = -c
        for k in (e, e - 4):
            p[k] = p.get(k, 0) - c
            if not p[k]: del p[k]
    return out
def circles(pd):                        # number of circles of the all-A state
    par = {}
    def find(x):
        while par.setdefault(x, x) != x: x = par[x]
        return x
    for a, b, c, d in pd: par[find(a)] = find(b); par[find(c)] = find(d)
    return len({find(x) for x in list(par)})
def parallel(pd, n):
    where = collections.defaultdict(list); out = []
    for i, x in enumerate(pd):
        for s, a in enumerate(x): where[a].append((i, s))
    def ext(i, s, k):                   # k-th copy, anticlockwise, of the end in slot s; glued to copy n-1-k at the other end
        a = pd[i][s]; return (a, k) if where[a][0] == (i, s) else (a, n - 1 - k)
    for i in range(len(pd)):
        for x in range(n):
            for y in range(n):
                out.append((ext(i, 0, x) if y == 0 else ("v", i, x, y), ext(i, 1, y) if x == n - 1 else ("h", i, x + 1, y),
                            ext(i, 2, n - 1 - x) if y == n - 1 else ("v", i, x, y + 1), ext(i, 3, n - 1 - y) if x == 0 else ("h", i, x, y)))
    ids = {}
    return [tuple(ids.setdefault(a, len(ids)) for a in x) for x in out]
def ext_coeff(pd): b = bracket(pd); return b.get(len(pd) + 2 * circles(pd) - 2, 0)
# two round circles, one entirely above the other, crossing twice: arcs p,q of the lower circle, r,s of the upper one
two = [("p", "r", "q", "s"), ("q", "r", "p", "s")]
print("two circles, one above the other: bracket", bracket(two), "all-A circles", circles(two))
for n in (1, 2, 3): e = parallel(two, n); print("  parallel n =", n, "crossings", len(e), "all-A circles", circles(e), "top exponent allowed", len(e) + 2 * circles(e) - 2, "true top exponent", max(bracket(e)), "coefficient", ext_coeff(e))
if len(sys.argv) > 1:
    T = collections.Counter(); show = []
    for line in open(sys.argv[1]):
        w = line.split("|")[0].split(); n = int(w[1])
        if n > 11 or "n" not in w[0][:3]: continue
        v = list(map(int, w[2:])); pd = [tuple(v[4 * i:4 * i + 4]) for i in range(n)]
        for side, q in (("A", pd), ("B", [x[1:] + x[:1] for x in pd])):   # turning every crossing exchanges A and B
            a, b = ext_coeff(q), ext_coeff(parallel(q, 2)); T[abs(a), abs(b)] += 1
            if abs(a) != abs(b) and len(show) < 6: show.append((w[0], side, a, b))
    print("non-alternating table knots, at most 11 crossings: (size for D, size for double) -> sides", dict(T)); print("first differences", show)
