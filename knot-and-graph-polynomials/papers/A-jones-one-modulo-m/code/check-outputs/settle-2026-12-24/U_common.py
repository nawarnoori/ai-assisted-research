# knot-tables/tangle-all/find_mutations.py uses this: shared code of the referee who compared the 89 knots for 5. How to run the programs: see README.md of the paper folder.
"""Shared code of referee U (89 knots for 5). Independent of the project's own programs.
Interpreter: a Python environment with SnapPy 3.3.2 and Regina 7.4.1 (see the report)."""
import re, functools
from pathlib import Path
import regina, snappy
# The folder of the paper is three folders above the folder of this file, both in code/ and in the joined folder tree/.
TEX = (Path(__file__).resolve().parents[3] / "paper.tex").read_text()

def block(name):
    return re.search(rf"BEGIN GENERATED {name}\n(.*?)% ?END GENERATED", TEX, re.S).group(1)

def appendix():
    return {int(a): b for a, b in re.findall(r"^ ?(\d+) (\S+)$", block("outside signatures"), re.M)}

def four():
    return dict(re.findall(r"^(1\S+) +(\S+)$", block("four signatures"), re.M))

def table():
    out = {}
    for line in block("outside table").splitlines():
        f = [x.strip() for x in line.split("&")]
        if len(f) == 8 and f[0].isdigit():
            out[int(f[0])] = dict(seed=re.sub(r"\\texttt\{(.*)\}", r"\1", f[1]).replace("\\", ""), c=f[2].strip("$"),
                                  by=f[3].strip("$"), size=int(f[4]), vol=float(f[5]), det=int(f[6]),
                                  form=f[7].split("$")[1])
        elif "replaced by" in line:
            text = line.split("replaced by")
            cs = [int(x) for x in re.findall(r"\$(\d+)\$", text[0])]
            fr = re.findall(r"\$(-?\d+(?:/\d+)?)\$", text[1])
            out[max(out)]["several"] = list(zip(cs, fr))
    return out

def add(p, q, shift, factor):
    for e, c in q.items():
        v = p.get(e + shift, 0) + factor * c
        if v: p[e + shift] = v
        else: p.pop(e + shift, None)

def bracket(pd):
    """Kauffman bracket (value 1 on a circle) by adding one crossing at a time; states are pairings of open arcs."""
    left = list(pd); open_arcs = set(); states = {frozenset(): {0: 1}}
    while left:
        x = max(left, key=lambda c: len(open_arcs & set(c)))
        left.remove(x); a, b, c, d = x; new = {}
        for state, poly in states.items():
            for (p1, p2), power in ((((a, b), (c, d)), 1), (((a, d), (b, c)), -1)):
                mate = {}
                for u, v in state: mate[u] = v; mate[v] = u
                loops = 0
                for u, v in (p1, p2):
                    if u == v: loops += 1; continue
                    eu = mate.pop(u, None) ; 
                    if eu is not None: mate.pop(eu)
                    if eu == v: loops += 1; continue
                    ev = mate.pop(v, None)
                    if ev is not None: mate.pop(ev)
                    # u open earlier: its other end is eu; otherwise u becomes a new open end
                    x1 = eu if eu is not None else u; x2 = ev if ev is not None else v
                    mate[x1] = x2; mate[x2] = x1
                key = frozenset((u, v) for u, v in mate.items() if u < v)
                q = {}; add(q, poly, power, 1)
                for _ in range(loops):
                    r = {}; add(r, q, 2, -1); add(r, q, -2, -1); q = r
                add(new.setdefault(key, {}), q, 0, 1)
        states = {k: v for k, v in new.items() if v}
        open_arcs ^= set(x) if len(set(x)) == 4 else {y for y in x if x.count(y) == 1}
    (poly,) = states.values()
    # every state closed one loop too many: divide by -(A^2 + A^-2)
    out = {}; rest = dict(poly)
    while rest:
        e = max(rest); c = -rest[e]; out[e - 2] = c
        add(rest, {e: 1, e - 4: 1}, 0, c)
    return out

def jones(pd):
    n = 2 * len(pd); w = 0
    for a, b, c, d in pd:
        assert (c - a) % n == 1                      # one strand numbered consecutively: a knot
        assert (b - d) % n in (1, n - 1)
        w += 1 if (b - d) % n == 1 else -1
    V = {}
    for e, c in bracket(pd).items():
        e -= 3 * w; c *= (-1) ** (w % 2)
        assert e % 4 == 0; V[-e // 4] = c
    assert sum(V.values()) == 1 and sum(e * c for e, c in V.items()) == 0 # V(1) = 1 and V'(1) = 0
    return V

def pd_of(link):
    return [tuple(x) for x in link.pdData()]

def link_of(sig):
    return regina.Link.fromKnotSig(sig)

def exterior(link):
    return snappy.Link([list(x) for x in link.pdData()]).exterior()

def strand_count(pd):
    """Number of components, by walking through the crossings."""
    where = {}
    for i, x in enumerate(pd):
        for j, arc in enumerate(x): where.setdefault(arc, []).append((i, j))
    seen, parts = set(), 0
    for arc in where:
        if arc in seen: continue
        parts += 1; i, j = where[arc][0]; start = (i, j)
        while True:
            seen.add(pd[i][j]); j = (j + 2) % 4; out = pd[i][j]; seen.add(out)
            e = where[out]; i, j = e[1] if e[0] == (i, j) else e[0]
            if (i, j) == start: break
    return parts
