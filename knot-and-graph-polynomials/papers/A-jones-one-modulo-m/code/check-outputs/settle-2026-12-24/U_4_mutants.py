# knot-tables/tangle-all/find_mutations.py uses this: the search for mutations between knots with equal volume. How to run the programs: see README.md of the paper folder.
"""Item 2, last part: are the knots with equal volume mutants? All closed curves that meet a diagram in four points are listed (pairs of
connected parts of the diagram joined by four arcs), and each part is turned in the three ways of a mutation. New knots are followed
again until nothing new appears. Knots are compared by SnapPy's isometry signature."""
import sys, itertools, collections, random
from U_common import *
app = appendix()

def faces(pd):
    where = {}
    for i, x in enumerate(pd):
        for j, a in enumerate(x): where.setdefault(a, []).append((i, j))
    other = {}
    for a, (p, q) in where.items(): other[p] = q; other[q] = p
    face = {}; n = 0
    for start in other:
        if start in face: continue
        p = start
        while p not in face:
            face[p] = n; i, j = other[p]; p = (i, (j - 1) % 4)       # follow the boundary of a region
        n += 1
    return where, face, n

def cuts(pd):
    """Quadruples of arcs in cyclic order met by a closed curve in general position."""
    where, face, n = faces(pd); assert n == len(pd) + 2
    side = {a: (face[p], face[q]) for a, (p, q) in where.items()}
    nb = collections.defaultdict(list)
    for a, (u, v) in side.items(): nb[u].append((a, v)); nb[v].append((a, u))
    out = set()
    for f0 in range(n):
        for a, f1 in nb[f0]:
            for b, f2 in nb[f1]:
                if b == a: continue
                for c, f3 in nb[f2]:
                    if c in (a, b): continue
                    for d, f4 in nb[f3]:
                        if f4 == f0 and d not in (a, b, c) and len({f0, f1, f2, f3}) == 4: 
                            r = (a, b, c, d); out.add(min([r[i:] + r[:i] for i in range(4)] + [r[::-1][i:] + r[::-1][:i] for i in range(4)]))
    return out

def part(pd, cut):
    where = {}
    for i, x in enumerate(pd):
        for a in x: where.setdefault(a, []).append(i)
    seen, todo = {where[cut[0]][0]}, [where[cut[0]][0]]
    while todo:
        for a in pd[todo.pop()]:
            if a not in cut:
                for j in where[a]:
                    if j not in seen: seen.add(j); todo.append(j)
    if not all(len([i for i in where[a] if i in seen]) == 1 for a in cut): return None
    return seen

def mutants(pd):
    for cut in cuts(pd):
        P = part(pd, cut)
        if P is None or len(P) < 2 or len(pd) - len(P) < 2: continue
        a, b, c, d = cut
        for kind, move in enumerate(({a: c, c: a, b: d, d: b}, {a: b, b: a, c: d, d: c}, {a: d, d: a, b: c, c: b})):
            new = []
            for i, x in enumerate(pd):
                if i in P:
                    y = tuple(("in", move[z]) if z in cut else z for z in x)
                    y = tuple(z[1] if isinstance(z, tuple) else z for z in y)
                    if kind: y = (y[1], y[0], y[3], y[2])            # seen from behind: order reversed, lower and upper strand exchanged
                    new.append(y)
                else: new.append(x)
            yield new

def signature(pd):
    M = snappy.Link([list(x) for x in pd]).exterior()
    for _ in range(40):
        if M.solution_type() == "all tetrahedra positively oriented": return M.isometry_signature()
        M.randomize()

def diagrams(sig, count):
    out = {sig}; L = link_of(sig)
    rnd = random.Random(1)
    for _ in range(count):
        K = link_of(sig); K.rewrite(1, 1) if False else None
        X = snappy.Link([list(x) for x in K.pdData()]); X.backtrack(rnd.randint(10, 60)); X.simplify("global")
        if len(X.crossings) <= L.size() + 2:
            out.add(regina.Link.fromPD([[a + 1 for a in x] for x in X.PD_code()]).knotSig())
    return out

if __name__ == "__main__":
    # These numbers are positions in the list of knots as it stood on 24 December 2026, when this program
    # was run; they are kept as they were. The table of the paper was numbered again later: the pair that
    # is 49 and 64 here is printed there as the knots 47 and 50. The script verify.py of the paper checks
    # the three groups of the printed table from stored drawings and does not use this program.
    for group in ([8, 9, 14, 39], [49, 64], [77, 78]):
        iso = {signature(pd_of(link_of(app[k]))): k for k in group}
        edges = set(); extra = collections.Counter()
        for k in group:
            tried = diagrams(app[k], 30); vols = set()
            for sig in tried:
                for new in mutants(pd_of(link_of(sig))):
                    s = signature(new)
                    if s in iso and iso[s] != k: edges.add((k, iso[s]))
                    elif s not in iso: extra[s] += 1
            print("knot", k, "diagrams tried", len(tried), flush=True)
        print("GROUP", group, "one mutation leads from/to:", sorted(edges), "| other knots reached:", len(extra), flush=True)
        for s in extra:
            M = snappy.Manifold(s) if s else None; print("     other knot, volume", M and M.volume(), "seen", extra[s], M and M.identify())
        for k in group:
            M = exterior(link_of(app[k])); M.dehn_fill((2, 0)); C = [c for c in M.covers(2)]
            N = C[0].filled_triangulation() if len(C) == 1 else None
            print("     double branched covering of", k, "homology", C[0].homology(), "volume", C[0].volume(), C[0].solution_type())
