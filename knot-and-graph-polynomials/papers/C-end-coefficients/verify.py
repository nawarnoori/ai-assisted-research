"""Recompute explicit claims of paper.tex and compare them with its text.

The generated blocks, and the phrases in the list SAYS, must stand in the text exactly as the script builds them from its own
values. For the other numbers of at least two digits in the list NUMBERS the script tests only that they occur in the text.
Numbers in the text which are in none of these lists were compared by hand. The file code/SHA256SUMS holds a check sum for every
stored file; if a file was changed, the script says which one.

Used for: all sections of the paper. How to run it is written in README.md; in short:

    python3 verify.py                  without a table of knots: the checks on table knots are left out, and the script says so
    KNOT_TABLES=FOLDER python3 verify.py      with a table: FOLDER/csv/3-12/*.csv are the tables of the prime knots with at most
                                       12 crossings from the Regina web site, and FOLDER/pylib may hold the Python module regina

Python 3.12 or later, g++ and the header files of the Boost library are needed. The script builds programs C, D, E, F, G and W of
Section 9 and a program for homology in a temporary folder, and runs at most three processes at a time.

Tables and polynomials in paper.tex stand between "% BEGIN GENERATED name" and "% END GENERATED name". The script makes each
such block again and compares it with the text. With the option --write it fills the blocks.

The table of links code/link-table/links.txt is not part of this folder. Without it five checks are skipped, and the script says so.
Only Regina (for the knot tables and as a second source of V) comes from outside; the bracket, the state circles, the loops and
the finite enumerations are computed by the functions below. Large runs are not repeated; the script reads their stored output.
"""
import collections
import csv
import glob
import hashlib
import itertools
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = HERE
TABLES = os.environ.get("KNOT_TABLES", "")
sys.path.insert(0, os.path.join(TABLES, "pylib"))
try:
    import regina
except ImportError:
    regina = None
failures, skipped, BLOCKS, SAYS = [], [], {}, []


def check(text, ok):
    print(("ok      " if ok else "FAILED  ") + text, flush=True)
    if not ok:
        failures.append(text)


def skip(text, table):
    """Report a check that is left out because a public table is not in this folder. README.md says where to get the table."""
    skipped.append(text)
    print(f"SKIPPED {text}: the table {table} is not in this folder (see README.md)", flush=True)


def read(*parts):
    with open(os.path.join(ROOT, *parts)) as handle:
        return handle.read()


# ------------------------------------------------ Laurent polynomials as {exponent: coefficient}

def add(*ps):
    out = collections.defaultdict(int)
    for p in ps:
        for e, c in p.items():
            out[e] += c
    return {e: c for e, c in out.items() if c}


def mul(p, q):
    out = collections.defaultdict(int)
    for a, x in p.items():
        for b, y in q.items():
            out[a + b] += x * y
    return {e: c for e, c in out.items() if c}


def power(p, k):
    out = {0: 1}
    for _ in range(k):
        out = mul(out, p)
    return out


DELTA = {2: -1, -2: -1}


def divide_by_delta(p):
    p, out = dict(p), {}
    while p:
        e = max(p)
        c = p[e]
        out[e - 2] = -c
        for k in (e, e - 4):
            p[k] = p.get(k, 0) - c
            if not p[k]:
                del p[k]
    return out


# ------------------------------------------------ diagrams: slots of a crossing in anticlockwise
# order starting from an end of the lower strand; the A-smoothing joins slots (0,1) and (2,3)

JOIN = {"A": ((0, 1), (2, 3)), "B": ((0, 3), (1, 2))}


def bracket(pd):
    """Kauffman bracket with value 1 on the circle, adding one crossing at a time."""
    left, seen, states = list(range(len(pd))), set(), {(): {0: 1}}
    while left:
        i = max(left, key=lambda j: sum(a in seen for a in pd[j]))
        left.remove(i)
        seen.update(pd[i])
        new = {}
        for key, poly in states.items():
            for kind, weight in (("A", 1), ("B", -1)):
                mate, loops = dict(key), 0
                for s, u in JOIN[kind]:
                    x, y = pd[i][s], pd[i][u]
                    if x == y or mate.get(x) == y:
                        mate.pop(x, None), mate.pop(y, None)
                        loops += 1
                        continue
                    ex, ey = mate.pop(x, x), mate.pop(y, y)
                    mate[ex], mate[ey] = ey, ex
                value = mul({weight: 1}, mul(poly, power(DELTA, loops)))
                key2 = tuple(sorted(mate.items(), key=repr))
                new[key2] = add(new.get(key2, {}), value)
        states = new
    assert list(states) == [()]
    return divide_by_delta(states[()])


def state(pd, kind):
    """Number of circles of the all-A or all-B state, and its loops (crossing, circle, foot, foot)."""
    ends = collections.defaultdict(list)
    for i, x in enumerate(pd):
        for s, a in enumerate(x):
            ends[a].append((i, s))
    partner = {s: u for pair in JOIN[kind] for s, u in (pair, pair[::-1])}
    feet, seen, n = collections.defaultdict(list), set(), 0
    for start in itertools.product(range(len(pd)), range(4)):
        if start in seen:
            continue
        x, k = start, 0
        while x not in seen:
            y = (x[0], partner[x[1]])
            seen |= {x, y}
            feet[x[0]].append((n, k))
            k += 1
            pair = ends[pd[y[0]][y[1]]]
            x = pair[1] if pair[0] == y else pair[0]
        n += 1
    loops = [(i, f[0][0], *sorted((f[0][1], f[1][1]))) for i, f in sorted(feet.items()) if f[0][0] == f[1][0]]
    return n, loops


def interlock(a, b):
    return a[0] != b[0] and a[1] == b[1] and (a[2] < b[2] < a[3]) != (a[2] < b[3] < a[3])


def graph(loops):
    return [sum(1 << j for j, b in enumerate(loops) if interlock(a, b)) for a in loops]


def f_sum(adj, live=None):
    """Sum of (-1)^|C| over the independent sets C of a graph given by neighbour bit masks."""
    if live is None:
        live = (1 << len(adj)) - 1
    if not live:
        return 1
    v = (live & -live).bit_length() - 1
    if not adj[v] & live:
        return 0
    rest = live & ~(1 << v)
    return f_sum(adj, rest) - f_sum(adj, rest & ~adj[v])


def rank2(rows):
    rows, r = list(rows), 0
    while rows:
        x = rows.pop()
        if x:
            r += 1
            rows = [y ^ x if y & (x & -x) else y for y in rows]
    return r


def structure(pd):
    """Genus, extreme coefficients by Bae-Morton, numbers of loops, joint rank, extreme degrees."""
    c, (sa, la), (sb, lb) = len(pd), state(pd, "A"), state(pd, "B")
    ga, gb, na = graph(la), graph(lb), len(la)
    joint = [m | sum(1 << (na + j) for j, y in enumerate(lb) if y[0] == x[0]) for x, m in zip(la, ga)]
    joint += [(m << na) | sum(1 << i for i, x in enumerate(la) if x[0] == y[0]) for y, m in zip(lb, gb)]
    assert (c + 2 - sa - sb) % 2 == 0
    return dict(g=(c + 2 - sa - sb) // 2, a=(-1) ** (sa - 1) * f_sum(ga), b=(-1) ** (sb - 1) * f_sum(gb),
                na=na, nb=len(lb), rank=rank2(joint), M=c + 2 * sa - 2, m=-c - 2 * sb + 2, sa=sa, sb=sb)


# ------------------------------------------------ 1. the graph lemmas (repeats the hand proofs)

print("--- 1. Finite claims about bipartite graphs")
for rho, expected in ((1, 1), (2, 16), (3, 8464)):
    vectors = range(1, 1 << rho)
    spanning = [s for k in range(rho, 1 << rho) for s in itertools.combinations(vectors, k) if rank2(s) == rho]
    table = collections.defaultdict(list)
    for X in spanning:
        for Y in spanning:
            p = len(X)
            rows = [sum(1 << (p + j) for j, y in enumerate(Y) if bin(x & y).count("1") & 1) for x in X]
            rows += [sum(1 << i for i, x in enumerate(X) if bin(x & y).count("1") & 1) for y in Y]
            assert rank2(rows) == 2 * rho
            table[abs(f_sum(rows))].append((len(rows), sorted(bin(r).count("1") for r in rows)))
    total = sum(map(len, table.values()))
    print("   rank", 2 * rho, "| pairs", total, "| {|f|: (pairs, fewest vertices)} =",
          {v: (len(x), min(x)[0]) for v, x in sorted(table.items())})
    check(f"rank {2 * rho}: {expected} pairs of spanning sets", total == expected)
    if rho == 1:
        check("rank 2: |f| = 1", set(table) == {1})
    if rho == 2:
        check("rank 4: |f| <= 2, and 2 only for the hexagon", set(table) == {0, 1, 2} and table[2] == [(6, [2] * 6)])
    if rho == 3:
        check("rank 6: |f| >= 2 needs at least seven vertices", min(x[0] for v in table if v >= 2 for x in table[v]) == 7)
hexagon = [(1 << (i + 1) % 6) | (1 << (i - 1) % 6) for i in range(6)]
ranks = collections.Counter()
for k in range(7):
    for X in itertools.combinations(range(6), k):
        for Y in itertools.permutations(range(6), k):
            m = hexagon + [h << 6 for h in hexagon]
            for a, b in zip(X, Y):
                m[a] |= 1 << (6 + b)
                m[6 + b] |= 1 << a
            ranks[rank2(m)] += 1
print("   two hexagons joined by a partial matching, {rank: number} =", dict(sorted(ranks.items())))
check("two hexagons: 13,327 matchings, smallest rank 8", sum(ranks.values()) == 13327 and min(ranks) == 8)

# ------------------------------------------------ 2. tangles: a pair (x, y) stands for x*[0] + y*[infinity]

print("--- 2. Tangle identities")


def plus(S, T):
    return (mul(S[0], T[0]), add(mul(S[0], T[1]), mul(S[1], T[0]), mul(DELTA, mul(S[1], T[1]))))


def turn(S):
    return (S[1], S[0])


def stack(S, T):
    return turn(plus(turn(S), turn(T)))


def scale(p, S):
    return (mul(p, S[0]), mul(p, S[1]))


ETA, ZETA = ({1: 1}, {-1: 1}), ({-1: 1}, {1: 1})
ok = all(stack(plus(turn(s), ZETA), ETA) == scale({3: -1}, plus(ETA, s)) for s in (({0: 1}, {}), ({}, {0: 1})))
check("(s^r + zeta) * eta = -A^3 (eta + s) on both basis tangles, hence for every s", ok)
check("eta + zeta = [0]", plus(ETA, ZETA) == ({0: 1}, {}))


def close(S):
    return add(mul(DELTA, S[0]), S[1])


def repeat(k, s):
    out = s
    for _ in range(k - 1):
        out = plus(out, s)
    return out


def ends_of(p):
    lo, hi = min(p), max(p)
    return (hi - lo) // 4, p[lo], p[hi]


def det_of(p):
    lo = min(p)
    return abs(sum(c * (-1) ** ((e - lo) // 4) for e, c in p.items()))


# ------------------------------------------------ 3. parallel copies of the two-circle diagram

print("--- 3. Two round circles, one above the other, and their parallels")


def circles_diagram(n):
    """n parallel copies of the two-circle diagram. U_i lies above W_j; copy 0 is the innermost.
    U_i meets W_{n-1},...,W_0 at the top point and W_0,...,W_{n-1} at the bottom; the same for W_j."""
    pd = []
    for i in range(n):
        for j in range(n):
            u, w = n - 1 - j, n - 1 - i                              # position of the top crossing on U_i, on W_j
            U = lambda k: ("U", i, k % (2 * n))
            W = lambda k: ("W", j, k % (2 * n))
            pd.append((W(w), U(u), W(w + 1), U(u + 1)))
            u, w = n + j, n + i                                      # and of the bottom crossing
            pd.append((W(w), U(u + 1), W(w + 1), U(u)))
    return pd


for n in (1, 2, 3):
    pd = circles_diagram(n)
    B, S = bracket(pd), structure(pd)
    print(f"   n = {n}: crossings {len(pd)}, s_A = {S['sa']}, extreme degree {S['M']}, largest degree {max(B)}, coefficient {B.get(S['M'], 0)}")
    check(f"n = {n}: 2n^2 crossings, s_A = n, bracket (-A^2-A^-2)^(2n-1), extreme coefficient {-1 if n == 1 else 0}",
          len(pd) == 2 * n * n and S["sa"] == n and B == power(DELTA, 2 * n - 1)
          and B.get(S["M"], 0) == S["a"] == (-1 if n == 1 else 0))

# ------------------------------------------------ 4. all prime knots with at most 12 crossings

print("--- 4. Prime knots with at most 12 crossings")
rows = []
for name in sorted(glob.glob(os.path.join(TABLES, "csv", "3-12", "*.csv"))) if TABLES and regina else ():
    with open(name) as handle:
        rows += [(r["name"], r["knot_sig"], r["dt_name"]) for r in csv.DictReader(handle)]


def double(pd):
    """The 2-parallel of a knot diagram given by a planar diagram code with arcs 1, ..., 2c."""
    n, out = 2 * len(pd), []
    for i, (a, b, c, d) in enumerate(pd):
        k = (lambda y: 1 - y) if b == d % n + 1 else (lambda y: y)
        for x in (0, 1):
            for y in (0, 1):
                low = (a, x) if y == 0 else ("v", i, x)
                top = (c, x) if y == 1 else ("v", i, x)
                lef = (d, k(y)) if x == 0 else ("h", i, y)
                rig = (b, k(y)) if x == 1 else ("h", i, y)
                out.append((low, rig, top, lef))
    return out


bad, counts, exceptions, V_of = collections.Counter(), collections.Counter(), [], {}
larger, smaller, doubles = collections.defaultdict(int), collections.defaultdict(int), collections.Counter()
first_double = None                                                 # fewest crossings, on either side
for name, sig, dt in rows:
    link = regina.Link.fromKnotSig(sig)
    pd = [tuple(int(x) for x in crossing) for crossing in link.pdData()]
    c, w = link.size(), link.writhe()
    bad["crossing number differs from the name"] += int(re.match(r"\d+", name).group()) != c
    J = link.jones()
    V = {e // 2: int(str(J[e])) for e in range(J.minExp(), J.maxExp() + 1) if int(str(J[e]))}
    B = bracket(pd)
    bad["own bracket differs from Regina"] += V != {-(e - 3 * w) // 4: (-1) ** w * x for e, x in B.items()}
    V_of[name] = V
    lo, hi = min(V), max(V)
    d, e = c - (hi - lo), sorted((abs(V[lo]), abs(V[hi])))
    S = structure(pd)
    a, b, g = abs(S["a"]), abs(S["b"]), S["g"]
    counts[d] += 1
    larger[c, d], smaller[c, d] = max(larger[c, d], e[1]), max(smaller[c, d], e[0])
    bad["Theorem A"] += d <= 3 and e[0] != 1
    bad["Theorem B"] += d == 2 and e[1] > (c - 2) // 3
    bad["Conjecture C"] += d == 3 and c >= 9 and e[1] > c // 4 + (c + 1) // 4 - 2
    bad["Bae-Morton formula"] += S["a"] != B.get(S["M"], 0) or S["b"] != B.get(S["m"], 0)
    bad["rank <= 2g"] += S["rank"] > 2 * g
    bad["potential ends <= kappa(g)"] += max(a, b) > {0: 1, 1: 1, 2: 2, 3: 3, 4: 5, 5: 8, 6: 13}[g]
    bad["d >= g + number of zeros"] += d < g + (a == 0) + (b == 0)
    bad["genus two lemma"] += g == 2 and ((a >= 2 and S["nb"] > 0) or (b >= 2 and S["na"] > 0))
    bad["genus three lemma"] += g == 3 and a >= 2 and b >= 2
    if d == 4 and e[0] > 1:
        exceptions.append((c, name, dt, V))
    if c <= 10:
        T = structure(double(pd))
        doubles[c] += 1
        bad["2-parallel: +-1 without loops, 0 with loops"] += (abs(T["a"]), abs(T["b"])) != (int(S["na"] == 0), int(S["nb"] == 0))
    if c <= 10 and (first_double is None or c < first_double[0]):
        for side, loops, value, degree in (("a", "na", a, "M"), ("b", "nb", b, "m")):
            if S[loops] and value and (first_double is None or c < first_double[0]):
                BB = bracket(double(pd))
                first_double = (c, name, side, S[side], BB.get(T[degree], 0), T[side])
if rows:
    print("   knots:", len(rows), "| d: number of knots", dict(sorted(counts.items())))
    check("2,977 prime knots read", len(rows) == 2977)
    for key in sorted(bad):
        check(f"no failure: {key}", bad[key] == 0)
    print("   larger end, d = 2:", {c: larger[c, 2] for c in range(8, 13)}, " d = 3:", {c: larger[c, 3] for c in range(9, 13)})
    check("d = 2: the maximum equals floor((c-2)/3) for c = 8..12", all(larger[c, 2] == (c - 2) // 3 for c in range(8, 13)))
    check("d = 3: the maximum equals floor(c/4)+floor((c+1)/4)-2 for c = 9..12",
          all(larger[c, 3] == c // 4 + (c + 1) // 4 - 2 for c in range(9, 13)))
    print("   smallest reduced table diagram with a loop and a potential end not 0 on that side"
          " (c, name, side, D, double by bracket, double by loops):", first_double)
    check("9nh_6: the potential end is +-2 for the diagram and 0 for its 2-parallel",
          first_double[:2] == (9, "9nh_6") and abs(first_double[3]) == 2 and first_double[4] == first_double[5] == 0)
    exceptions.sort()
    per_c = collections.Counter(c for c, *_ in exceptions)
    print("   d = 4 without an end +-1:", dict(per_c), [(x[1], x[2]) for x in exceptions])


def tex_poly(V):
    text = ""
    for e in sorted(V):
        c, size = V[e], abs(V[e])
        p = "" if e == 0 else "t" if e == 1 else "t^{%d}" % e
        text += ("-" if c < 0 else "+" if text else "") + (p if size == 1 and p else f"{size}{p}")
    return text


def positive(V):
    """V or the polynomial of the mirror image, whichever has the larger sum of extreme powers."""
    W = {-e: c for e, c in V.items()}
    return max((V, W), key=lambda U: (min(U) + max(U), [U.get(e, 0) for e in range(min(U), max(U) + 1)]))


def tt(name):
    return r"\texttt{" + name.replace("_", r"\_") + "}"


# Dasbach-Lowrance, arXiv 1604.03501v2, Example 4.3 and Table 1 (pp. 13-15): 11n95 and these knots 12nN
DL_TABLE = {253, 254, 280, 323, 356, 375, 452, 706, 729, 811, 873}
if rows:
    check("the twelve exceptions are 11n95 and the eleven knots of Table 1 of Dasbach and Lowrance",
          {(c, int(dt.split("_")[1])) for c, n, dt, V in exceptions} == {(11, 95)} | {(12, k) for k in DL_TABLE})
    wanted = [x for x in exceptions if x[0] == 11] + [x for x in exceptions if x[1] == "12nh_746"]
    BLOCKS["exceptions"] = "\n".join(f"{tt(n)} & ${re.match(r"\d+[an]", dt).group()[:-1]}n_{{{int(dt.split("_")[1])}}}$ & ${tex_poly(positive(V))}$" + r"\\" for c, n, dt, V in wanted)
    BLOCKS["double example"] = (f"the diagram with ${first_double[0]}$ crossings of {tt(first_double[1])} in Regina's table, where one of "
                                f"$\\alpha$, $\\beta$ is $\\pm{abs(first_double[3])}$ for $D$ and ${first_double[4]}$ for $D^2$")

# ------------------------------------------------ 5. the examples that attain the bounds

if not rows:
    print("   NOT CHECKED: no table of knots (see the first lines of this file); the checks on table knots and two blocks of paper.tex are left out")
print("--- 5. Rings of rational tangles")
two_thirds, half = turn(plus(ZETA, turn(repeat(2, ETA)))), turn(repeat(2, ZETA))


def ring(k, n, tangle):
    return close(plus(turn(repeat(k, ETA)), repeat(n, tangle)))


ok_knots = ok_links = True
for n in range(2, 14):
    for k in (2, 3, 4):
        B, c = ring(k, n, two_thirds), 3 * n + k
        span, x, y = ends_of(B)
        ok_knots &= span == c - 2 and sorted((abs(x), abs(y))) == [1, n] and n == (c - 2) // 3 and det_of(B) == 3 ** (n - 1) * (2 * n * k - 3)
    for k in (2, 3):
        B, c = ring(k, n, half), 2 * n + k
        span, x, y = ends_of(B)
        ok_links &= span == c - 2 and sorted((abs(x), abs(y))) == [1, n] and n == (c - 2) // 2 and det_of(B) == 2 ** (n - 1) * (n * k - 2)
check("(-1/k, 2/3, ..., 2/3), k = 2, 3, 4, n = 2..13: span c-2, ends 1 and n, determinant 3^(n-1)(2nk-3)", ok_knots)
check("(-1/k, 1/2, ..., 1/2), k = 2, 3, n = 2..13: span c-2, ends 1 and n, determinant 2^(n-1)(nk-2)", ok_links)


def shape(p, step):
    lo = min(p)
    q = tuple((( e - lo) // step, abs(c)) for e, c in sorted(p.items()))
    top = q[-1][0]
    return min(q, tuple(sorted((top - e, c) for e, c in q)))


if rows:
    shapes = collections.defaultdict(list)
    for name, V in V_of.items():
        shapes[shape(V, 1)].append(name)
    for n, k in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3)):
        found = [x for x in shapes[shape(ring(k, n, two_thirds), 4)] if int(re.match(r"\d+", x).group()) == 3 * n + k]
        print(f"   n = {n}, k = {k}: prime table knots with {3 * n + k} crossings and the same |coefficients|:", found)
        check(f"such a table knot exists for n = {n}, k = {k}", bool(found))
# connected sum of a ring knot with its mirror image
ok = True
for n in range(2, 14):
    B = ring(2, n, two_thirds)
    span, x, y = ends_of(mul(B, {-e: c for e, c in B.items()}))
    ok &= span == 2 * (3 * n + 2) - 4 and abs(x) == abs(y) == n
check("K # mirror K for k = 2, n = 2..13: span 2c-4 and both ends of size n", ok)

# Manchon, arXiv math/0201160: arithmetic of Theorem 5, and the diagrams K(r,s;alpha,beta) of Theorem 9


def manchon(r, s, al, be):
    """The diagram K(r,s;alpha,beta), read off Manchon's figure: an outer and an inner ring of columns, joined by two twists.
    Corners of a crossing are NW, NE, SW, SE; '/' or '\\\\' is the direction of the upper strand."""
    types, glue = [], {}

    def crossing(kind):
        types.append(kind)
        return len(types) - 1

    def join(p, q):
        glue[p], glue[q] = q, p

    def pair(kind):                                                 # two crossings side by side
        u, v = crossing(kind), crossing(kind)
        join((u, "NE"), (v, "NW")), join((u, "SE"), (v, "SW"))
        return {"NW": (u, "NW"), "NE": (v, "NE"), "SW": (u, "SW"), "SE": (v, "SE")}

    def single(kind):
        u = crossing(kind)
        return {k: (u, k) for k in ("NW", "NE", "SW", "SE")}

    def column(kind, long, gap=None):                               # gap: the side left open for a twist
        top, low = pair(kind) if long else single(kind), single(kind)
        out = {"NW": top["NW"], "NE": top["NE"], "SW": low["SW"], "SE": low["SE"]}
        for side in "WE":
            if side == gap:
                out["gap"] = (top["S" + side], low["N" + side])
            else:
                join(top["S" + side], low["N" + side])
        return out

    def twist(kind, k, long):
        parts = [pair(kind) if long else single(kind)] + [single(kind) for _ in range(k - 1)]
        for u, v in zip(parts, parts[1:]):
            join(u["SW"], v["NW"]), join(u["SE"], v["NE"])
        return {"NW": parts[0]["NW"], "NE": parts[0]["NE"], "SW": parts[-1]["SW"], "SE": parts[-1]["SE"]}

    outer = [column("/", False)] + [column("\\", True, {s - 2: "E", s - 1: "W"}.get(i)) for i in range(s)]
    inner = [column("/", True, "W" if i == 0 else None) for i in range(r - 1)] + [column("\\", False), column("/", True, "E")]
    for cols in (outer, inner):
        for u, v in zip(cols, cols[1:] + cols[:1]):
            join(u["NE"], v["NW"]), join(u["SE"], v["SW"])
    A, B = twist("\\", al, True), twist("/", be, False)
    for col, tw, side in ((outer[-2], A, "W"), (inner[0], A, "E"), (inner[-1], B, "W"), (outer[-1], B, "E")):
        join(col["gap"][0], tw["N" + side]), join(col["gap"][1], tw["S" + side])
    label = {p: min(p, q) for p, q in glue.items()}
    assert len(label) == 4 * len(types)
    return [tuple(label[i, k] for k in (("NW", "SW", "SE", "NE") if kind == "/" else ("NE", "NW", "SW", "SE")))
            for i, kind in enumerate(types)]


def components(pd):
    where, seen, n = collections.defaultdict(list), set(), 0
    for i, x in enumerate(pd):
        for k, a in enumerate(x):
            where[a].append((i, k))
    for x in itertools.product(range(len(pd)), range(4)):
        n += x not in seen
        while x not in seen:
            y = (x[0], (x[1] + 2) % 4)
            seen |= {x, y}
            p = where[pd[y[0]][y[1]]]
            x = p[1] if p[0] == y else p[0]
    return n


check("Manchon, Theorem 5: 12(r+s)+2 crossings minus span 9(r+s)+3 is 3(r+s)-1",
      all(12 * n + 2 - (36 * n + 12) // 4 == 3 * n - 1 for n in range(100)))
for r, s in itertools.product((2, 3), repeat=2):
    pd = manchon(r, s, 2, 2)
    span, x, y = ends_of(bracket(pd))
    print(f"   Manchon K({r},{s};2,2): crossings {len(pd)}, components {components(pd)}, span {span}, ends {x} {y}")
    check(f"K({r},{s};2,2): a knot, 3(r+s)+9 crossings, span 3(r+s)+4, difference 5, ends r and s",
          components(pd) == 1 and len(pd) == 3 * (r + s) + 9 and span == 3 * (r + s) + 4 and (abs(x), abs(y)) == (r, s))
    # the exponents M = 7r+5s+3alpha+beta+3 and m = -5r-7s-alpha-3beta-5 displayed in Theorem 9 are the potential extreme ones
    top, low, B = 7 * r + 5 * s + 11, -5 * r - 7 * s - 13, bracket(pd)
    x = structure(pd)
    check(f"K({r},{s};2,2): the displayed exponents {top} and {low} are the potential extreme ones with coefficient 0, the true degrees are {top - 4} and {low + 4}",
          (x["M"], x["m"], x["a"], x["b"]) == (top, low, 0, 0) and (max(B), min(B)) == (top - 4, low + 4))
    if r == s == 2:
        SAYS.append((f"the diagram has ${len(pd)}$ crossings, $M={top}$ and $m={low}$; the extreme degrees are ${max(B)}$ and ${min(B)}$, "
                     f"and the span is ${max(B) - min(B)}$, while the displayed formula gives ${top - low}$", 1))

# ------------------------------------------------ 5b. Theorem B with the number of components

print("--- 5b. Theorem B with the number of components, and the kernel of the Laplacian matrix")


def bound(c, mu):
    return min((c + mu - 3) // 3, (c - 2) // 2)


def attained(c, mu):
    """The pairs for which the paper says that the bound is attained."""
    return c >= 8 if mu == 1 else c >= 7 if mu == 2 else c == 2 * mu or c >= 2 * mu + 2


def nullities(pd):
    """Dimensions of the kernels of the Laplacian matrices modulo 2 of the two checkerboard graphs of a connected plane diagram."""
    where = collections.defaultdict(list)
    for i, x in enumerate(pd):
        for k, a in enumerate(x):
            where[a].append((i, k))
    # Corner k of a crossing lies between its slots k and k+1. Walk along the arc at slot k+1 to the next corner of the same region.
    region, number = {}, 0
    for start in itertools.product(range(len(pd)), range(4)):
        if start in region:
            continue
        x = start
        while x not in region:
            region[x] = number
            end = (x[0], (x[1] + 1) % 4)
            p = where[pd[end[0]][end[1]]]
            x = p[1] if p[0] == end else p[0]
        number += 1
    assert number == len(pd) + 2                                    # the diagram is drawn on the sphere
    out = []
    for colour in (0, 1):
        # The corners 0 and 2 of a crossing have one colour, 1 and 3 the other; carry the colours from crossing to crossing.
        first, todo = {0: colour}, [0]
        while todo:
            i = todo.pop()
            for k in range(4):
                for j, l in where[pd[i][k]]:
                    if j not in first:
                        # the region at corner k of crossing i, which lies next to slot k, is the one at corner l-1 of crossing j
                        first[j] = (first[i] + k + l - 1) % 2
                        todo.append(j)
        rows = collections.defaultdict(int)
        for i in range(len(pd)):
            u, v = region[i, first[i]], region[i, first[i] + 2]
            rows[u], rows[v] = rows[u], rows[v]
            if u != v:
                rows[u] ^= (1 << u) | (1 << v)
                rows[v] ^= (1 << u) | (1 << v)
        out.append(len(rows) - rank2(rows.values()))
    return out


def odd_at_one(B):
    return abs(sum(B.values()))


ok_table = ok_kernel = True
reached, occurring, number_of_links, with_two = set(), set(), 0, 0
small = {}
# The table of links is not part of this folder, because it was made by other people. Without it the checks on its links are left out.
LINKS = os.path.join("code", "link-table", "links.txt")
have_links = os.path.exists(os.path.join(ROOT, LINKS))
for record in read(LINKS).splitlines() if have_links else ():
    name, c, mu, alternating, code = record.split("|")
    c, mu, code = int(c), int(mu), [int(x) for x in code.split(",")]
    pd = [tuple(code[i:i + 4]) for i in range(0, len(code), 4)]
    B = bracket(pd)
    span, x, y = ends_of(B)
    e = max(abs(x), abs(y))
    ok_kernel &= nullities(pd) == [mu, mu] and components(pd) == mu and odd_at_one(B) == 2 ** (mu - 1) and len(pd) == c
    if name == "12n_814":
        check("12n_814: d = 3 and ends 4 and 1; with an unknot added c - span V = 2 and the end 4 exceeds the bound 3",
              c == 12 and c - span == 3 and sorted((abs(x), abs(y))) == [1, 4] and bound(12, 2) == 3)
        continue
    number_of_links += 1
    ok_table &= (alternating == "Y") == (span == c)
    if c <= 7 and mu > 1 and span < c:
        small[name] = (c, mu, c - span, e)
    if c - span == 2:
        with_two += 1
        occurring.add((mu, c))
        ok_table &= e <= bound(c, mu) and min(abs(x), abs(y)) == 1
        if e == bound(c, mu):
            reached.add((mu, c))
if have_links:
    print(f"   {number_of_links} links, {with_two} of them with d = 2; the bound is attained for (mu, c) in", sorted(reached))
    print("   non-alternating links with at most 7 crossings and more than one component (c, mu, d, larger end):", small)
    check("Theorem B with the number of components holds for all links of the table with at most 11 crossings", ok_table and with_two > 0)
    check("the bound is attained for every pair (mu, c) for which the table has a link with d = 2, and all these pairs are among those of the paper",
          reached == occurring and all(attained(c, mu) for mu, c in reached))
    check("non-alternating links with at most 7 crossings: L6n1 (3 components), L7n1 and L7n2 (2 components)",
          {k: v[:2] for k, v in small.items()} == {"L6n1": (6, 3), "L7n1": (7, 2), "L7n2": (7, 2)} and all(v[2] == 2 for v in small.values()))
    SAYS.append((f"on the ${number_of_links}$ links with at most $11$ crossings", 1))
else:
    for text in ("the crossing number, the span and the ends of the knot 12n_814", "Theorem B with the number of components on the links with at most 11 crossings",
                 "the pairs (mu, c) for which a link of the table attains the bound", "the non-alternating links with at most 7 crossings",
                 "the number of links of the table that the paper prints"):
        skip(text, LINKS)

# random closed braids: here the number of crossings of the diagram stands in place of c(L). If L is not split and c(D) - span V = 2,
# then c(D) = c(L), or d(L) <= 1 and both ends are +-1; so the bound also holds with c(D) if c(D) >= 5.
rng, tried, found, ok_random, by_mu = random.Random(27122026), 0, 0, True, collections.Counter()
seen_types = set()
while found < 1500:
    strands, length = rng.choice((2, 3, 3, 4, 4, 5)), rng.randint(5, 12)
    main = [rng.choice((1, 1, 1, -1)) for _ in range(strands)]      # a preferred sign for each generator gives many diagrams with small d
    word = [(k, main[k] if rng.random() < 0.8 else -main[k]) for k in (rng.randrange(strands - 1) for _ in range(length))]
    if len({k for k, _ in word}) < strands - 1:
        continue
    tried += 1
    now, fresh, pd = list(range(strands)), strands, []
    for k, sign in word:
        bl, br, tl, tr = now[k], now[k + 1], fresh, fresh + 1
        fresh += 2
        now[k], now[k + 1] = tl, tr
        pd.append((bl, br, tr, tl) if sign > 0 else (br, tr, tl, bl))
    closing = dict(zip(now, range(strands)))
    pd = [tuple(closing.get(a, a) for a in x) for x in pd]
    mu, B = components(pd), bracket(pd)
    if tried % 5 == 0:
        ok_kernel &= nullities(pd) == [mu, mu] and odd_at_one(B) == 2 ** (mu - 1)
    span, x, y = ends_of(B)
    if length - span != 2 or det_of(B) == 0:                        # determinant 0 is left out, because the link could be split
        continue
    found += 1
    by_mu[mu] += 1
    seen_types.add((mu, length, tuple(sorted(B.items()))))
    ok_random &= max(abs(x), abs(y)) <= bound(length, mu) and min(abs(x), abs(y)) == 1
print(f"   random closed braids: {tried} diagrams, {found} with c(D) - span V = 2 and determinant not 0, by components {dict(sorted(by_mu.items()))}, "
      f"{len(seen_types)} different (components, crossings, bracket)")
check("the bound holds for all of them", ok_random)
check("both Laplacian matrices have a kernel of dimension mu, and |bracket at A = 1| is 2^(mu-1), for " + ("all links of the table and " if have_links else "")
      + "every fifth random diagram", ok_kernel)

# the Montesinos links with mu >= 2 components in Section 7: parts -1/k, h times 1/2, a times 2/3, b times 3/5
three_fifths = turn(plus(ZETA, turn(plus(ETA, half))))
ok_ring, pairs = True, set()
for k, b, h, a in itertools.product((2, 4), (0, 1), range(1, 8), range(0, 5)):
    n, c, mu = h + a + b, k + 2 * h + 3 * a + 4 * b, h + 1
    if (k, b) == (4, 1) or n < 2 or c > 16:
        continue
    B = turn(repeat(k, ETA))
    for part in [half] * h + [two_thirds] * a + [three_fifths] * b:
        B = plus(B, part)
    B = close(B)
    span, x, y = ends_of(B)
    value = Fraction(-1, k) + Fraction(h, 2) + Fraction(2 * a, 3) + Fraction(3 * b, 5)
    ok_ring &= span == c - 2 and sorted((abs(x), abs(y))) == [1, n] and n == bound(c, mu) and odd_at_one(B) == 2 ** (mu - 1)
    ok_ring &= det_of(B) == k * 2 ** h * 3 ** a * 5 ** b * value > 0
    pairs.add((mu, c))
check(f"the {len(pairs)} Montesinos links with mu >= 2 components and at most 16 crossings: d = 2, larger end n = the bound, number of components, determinant", ok_ring)
check("they give all pairs (mu, c) with 2 <= mu, c <= 16 for which the paper says that the bound is attained",
      pairs == {(mu, c) for mu in range(2, 9) for c in range(6, 17) if attained(c, mu)})
ok = True
for mu, c in itertools.product(range(3, 60), range(8, 130)):
    if not attained(c, mu):
        # c = 2P would give mu = c/2, and c = 2P+1 would give mu = (c-3)/2
        ok &= bound(c, mu) == (c - 2) // 2 and 2 * mu != c - 3 * (c % 2)
check("for mu >= 3 and all other c >= 8 the minimum is floor((c-2)/2), and neither mu = c/2 nor mu = (c-3)/2", ok)

# ------------------------------------------------ 6. numbers copied from the output files of the large runs

print("--- 6. Numbers read from recorded output files (these runs are not repeated here)")


census = read("code", "knot-tables", "conjecture_end_coefficients_by_defect.txt")
data = {}
for d, knots, body in re.findall(r"d = (\d+), knots in all: (\d+)\n((?:   .*\n)+)", census):
    line = dict(re.findall(r"   ([a-z ]+?)  +((?:\d+ *)+)\n", body))
    ns = [int(x) for x in line["crossings n"].split()]
    data[int(d)] = (int(knots), ns, [int(x) for x in line["largest smaller end"].split()], [int(x) for x in line["largest larger end"].split()])
for d in (2, 3, 4):
    print("   d =", d, data[d])
check("census, d = 2, c = 8..19: maximum floor((c-2)/3), smaller end 1", data[2][1] == list(range(8, 20))
      and all(m == (c - 2) // 3 for c, m in zip(data[2][1], data[2][3])) and set(data[2][2]) == {1})
check("census, d = 3, c = 9..19: maximum as in Conjecture C, smaller end 1", data[3][1] == list(range(8, 20))
      and all(m == c // 4 + (c + 1) // 4 - 2 for c, m in list(zip(data[3][1], data[3][3]))[1:]) and set(data[3][2]) == {1})
by = {d: dict(zip(data[d][1], zip(data[d][2], data[d][3]))) for d in (2, 3, 4)}
cs = range(8, 20)
BLOCKS["maxima"] = "\n".join([
    "$c$ & " + " & ".join(map(str, cs)) + r"\\", r"\hline",
    "$d=2$, larger end & " + " & ".join(str(by[2][c][1]) for c in cs) + r"\\",
    "$d=3$, larger end & " + " & ".join(str(by[3][c][1]) for c in cs) + r"\\",
    "$d=4$, smaller end & " + " & ".join(str(by[4][c][0]) if c in by[4] else "--" for c in cs) + r"\\"])
first, second = (read("code", "knot-tables", "first-set", x) for x in ("check_knots_upto14.txt", "check_knots_15n.txt"))
n1, n2 = (int(re.match(r"knots (\d+)", x).group(1)) for x in (first, second))
h1, h2 = (int(re.search(r"with d<=3 (\d+)", x).group(1)) for x in (first, second))
print("   first program:", n1, "+", n2, "=", n1 + n2, "knots, of which d <= 3:", h1 + h2)
links = read("code", "knot-tables", "second-set", "F_all_link_diagrams.txt")
top = int(re.search(r"n=12 .*drawings (\d+)", links).group(1))
low = int(re.search(r"n=12 .*?c\(D\)-span<=3: (\d+)", links, re.S).group(1))
ten = int(re.search(r"n=10 .*?span=4 with no end \+-1: (\d+)", links, re.S).group(1))
print("   second program: diagrams with 12 crossings", top, "| c(D)-span <= 3:", low, "| 10 crossings, difference 4, no end +-1:", ten)
print("   links, difference 2, maxima:", re.findall(r"n=(\d+) .*links (\d+)", links))
check("no failure in any recorded output", "FAIL" not in links and "FAIL" not in read("code", "knot-tables", "second-set", "F_knots.txt")
      and "failures: {} {}" in first and "failures: {} {}" in second)
check("links, c = 6..12: maximum floor((c-2)/2)", all(int(m) == (int(c) - 2) // 2 for c, m in re.findall(r"n=(\d+) .*links (\d+)", links) if int(c) >= 6))
check("no exception with difference 4 below 10 crossings", re.search(r"^(.*?)n=10 ", links, re.S).group(1).count("span=4 with no end") == 0)
NUMBERS = [n1, n2, n1 + n2, h1 + h2, top, low, data[2][0], data[3][0], data[4][0]]

# ------------------------------------------------ 7. the section on every Turaev genus

print("--- 7. The constants kappa(r)")

random.seed(20261224)
FIB = [0, 1]
while len(FIB) < 60:
    FIB.append(FIB[-1] + FIB[-2])


def f_fast(adj, live):
    """The same sum as f_sum, with the vertex of largest degree removed first and values stored."""
    memo = {}

    def go(s):
        if not s:
            return 1
        if s not in memo:
            best, m = (-1, 0), s
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                best = max(best, (bin(adj[v] & s).count("1"), v))
                if not adj[v] & s:
                    memo[s] = 0
                    return 0
            rest = s & ~(1 << best[1])
            memo[s] = go(rest) - go(rest & ~adj[best[1]])
        return memo[s]
    return go(live)


def whole(adj):
    return (1 << len(adj)) - 1


def word_graph(word):
    """Interlacement graph of a chord word; also the pairs of places of the chords."""
    places = collections.defaultdict(list)
    for i, c in enumerate(word):
        places[c].append(i)
    ch = [places[c] for c in sorted(places)]
    adj = [sum(1 << j for j, q in enumerate(ch) if (p[0] < q[0] < p[1]) != (p[0] < q[1] < p[1])) for p in ch]
    return adj, ch


def naji(adj):
    """Circle graph or not, by Naji's equations (Geelen and Lee, Theorem 1.1)."""
    n, basis = len(adj), {}
    one = 1 << n * n
    var = lambda u, v: 1 << (u * n + v)

    def rows():
        for v in range(n):
            for w in range(v + 1, n):
                if adj[v] >> w & 1:
                    yield var(v, w) | var(w, v) | one
                for x in range(n):
                    if x != v and x != w:
                        a, b = adj[x] >> v & 1, adj[x] >> w & 1
                        if adj[v] >> w & 1 and not a and not b:
                            yield var(x, v) | var(x, w)
                        if not adj[v] >> w & 1 and a and b:
                            yield var(v, w) | var(w, v) | var(x, v) | var(x, w) | one
    for r in rows():
        while r:
            p = r & -r
            if p == one:
                return False
            if p not in basis:
                basis[p] = r
                break
            r ^= basis[p]
    return True


def connected_graphs(n):
    """Connected simple graphs on n points up to isomorphism, as lists of edges."""
    pairs = list(itertools.combinations(range(n), 2))
    index = {frozenset(p): i for i, p in enumerate(pairs)}
    maps = [[index[frozenset((p[a], p[b]))] for a, b in pairs] for p in itertools.permutations(range(n))]
    seen = set()
    for g in range(1 << len(pairs)):
        if g in seen:
            continue
        edges = [i for i in range(len(pairs)) if g >> i & 1]
        seen |= {sum(1 << m[i] for i in edges) for m in maps}
        part = {0}
        for _ in range(n):
            part |= {x for i in edges for x in pairs[i] if part & set(pairs[i])}
        if len(part) == n:
            yield [pairs[i] for i in edges]


def cut_graph(edges, cuts):
    k = len(edges)
    adj = [sum(1 << (k + j) for j, c in enumerate(cuts) if c >> i & 1) for i in range(k)]
    return adj + list(cuts)


def edge_cuts(edges, n):
    return [sum(1 << i for i, (a, b) in enumerate(edges) if (s >> a ^ s >> b) & 1) for s in range(1, 1 << (n - 1))]


def search(r):
    """Largest |f| over circle graphs made of the edges of a connected graph on r+1 points and at most as many cuts,
    none of which contains another. A new program; it uses Naji's equations to recognise circle graphs."""
    best, count = 0, 0
    for edges in connected_graphs(r + 1):
        def grow(cuts, rest):
            nonlocal best, count
            adj = cut_graph(edges, cuts)
            count += 1
            best = max(best, abs(f_fast(adj, whole(adj))))
            if len(cuts) == len(edges):
                return
            good = [c for c in rest if all(c & ~d and d & ~c for d in cuts) and naji(cut_graph(edges, cuts + [c]))]
            for i, c in enumerate(good):
                grow(cuts + [c], good[i + 1:])
        grow([], edge_cuts(edges, r + 1))
    return best, count


for r in (1, 2, 3, 4):
    best, count = search(r)
    print(f"   exhaustive search, r = {r}: {count} sets of cuts, largest |f| = {best}")
    check(f"kappa({r}) = {FIB[r + 1]} by a search written for this script", best == FIB[r + 1])


# the zigzag graphs: corner j of P is the place 2j, corner j - 1/2 of P' the place 2j - 1, modulo 2m

def cut_off(order):
    alive, lines = sorted(order), set()
    for v in order:
        k = alive.index(v)
        if len(alive) > 1:
            lines |= {frozenset((v, alive[k - 1])), frozenset((v, alive[(k + 1) % len(alive)]))}
        alive.remove(v)
    return sorted(tuple(sorted(x)) for x in lines)


def crossing_graph(P, Q):
    cross = lambda a, b: (a[0] < b[0] < a[1]) != (a[0] < b[1] < a[1]) and not set(a) & set(b)
    lines = P + Q
    return [sum(1 << j for j, b in enumerate(lines) if (i < len(P)) != (j < len(P)) and cross(a, b))
            for i, a in enumerate(lines)]


def zigzag(m):
    P = [0] + [s * 2 * k for k in range(1, m) for s in (-1, 1)]
    Q = [s * (2 * k - 1) for k in range(1, m + 1) for s in (-1, 1)]
    return cut_off([x % (2 * m) for x in P[:m]]), cut_off([x % (2 * m) for x in Q[:m]])


def chord_word(lines, places, doubled):
    """Ends at one corner are ordered so that lines of one polygon stay disjoint; doubled: two parallel chords each."""
    word, first = [], set()
    for p in range(places):
        here = sorted(((sum(a) - 2 * p) % places, i) for i, a in enumerate(lines) if p in a)[::-1]
        for _, i in here:
            word += ([(i, 1), (i, 0)] if i in first else [(i, 0), (i, 1)]) if doubled else [(i, 0)]
            first.add(i)
    return word


def chord_diagram(word):
    """Planar diagram code of the diagram whose all-A state is the circle carrying these chords.
    One class of chords lies inside and the other outside; arc k follows place k."""
    adj, ch = word_graph(word)
    n, side = len(word), {}
    for s in range(len(ch)):
        if s not in side:
            side[s], todo = 0, [s]
            while todo:
                v = todo.pop()
                for w in range(len(ch)):
                    if adj[v] >> w & 1:
                        if w not in side:
                            side[w] = 1 - side[v]
                            todo.append(w)
                        assert side[w] != side[v]
    pd = []
    for i, (p, q) in enumerate(ch):
        x = ((p - 1) % n, p, (q - 1) % n, q)                        # cyclic order around a chord on one side of the circle
        pd.append(x if side[i] == 0 else (x[1], x[0], x[3], x[2]))
    return pd


KNOWN, ok_f, ok_steps, ok_diagram, ok_knot, ok_bracket, ok_both = {}, True, True, True, True, [], True
for m in range(2, 15):
    P, Q = zigzag(m)
    adj = crossing_graph(P, Q)
    KNOWN[m] = adj
    val = {k: (-1) ** (k - 1) * FIB[k] for k in range(1, m + 1)}
    ok_f &= len(adj) == 4 * m - 6 and rank2(adj) == 2 * (m - 1) and f_fast(adj, whole(adj)) == val[m]
    if m >= 4:
        x = len(P) + Q.index((1, 2 * m - 1))
        rest = whole(adj) & ~(1 << x)
        ok_steps &= f_fast(adj, rest) == val[m - 2] and f_fast(adj, rest & ~adj[x]) == val[m - 1]
    for doubled in (False, True):
        word = chord_word(P + Q, 2 * m, doubled)
        pd = chord_diagram(word)
        (sa, la), (sb, _) = state(pd, "A"), state(pd, "B")
        ga = graph(la)
        ok_diagram &= sa == 1 and len(la) == len(pd) == (4 * m - 6) * (1 + doubled)
        ok_diagram &= (len(pd) + 2 - sa - sb) // 2 == m - 1 and f_fast(ga, whole(ga)) == val[m]
        if doubled:
            ok_knot &= components(pd) == 1 and len(pd) == 8 * (m - 1) - 4
        if m <= 7:
            ok_bracket.append(bracket(pd).get(len(pd) + 2 * sa - 2, 0) == val[m])
        if m == 3 and not doubled:
            check("the hexagon diagram with 6 crossings has 3 components, and its matrix M+I has a kernel of dimension 2",
                  components(pd) == 3 and rank2([row | 1 << i for i, row in enumerate(ga)]) == 4)
        if doubled and m <= 11:
            B = bracket(pd)
            ok_both &= not state(pd, "B")[1] and (B[max(B)], B[min(B)]) == (val[m], 1)
            ok_both &= max(B) - min(B) == 4 * (len(pd) - (m - 1)) and (max(B), min(B)) == (len(pd) + 2 * sa - 2, -len(pd) - 2 * sb + 2)
            ok_both &= len(pd) % 2 == 0                             # so the writhe is even, and V has the same coefficients
check("zigzag graphs, g = 1..13: 4g-2 vertices, rank 2g, f = (-1)^g F_(g+1)", ok_f)
check("the two steps of the recursion, g = 3..13", ok_steps)
check("their diagrams and the doubled ones: all-A state one circle, genus g, all crossings loops, f as before", ok_diagram)
check("the doubled diagrams are knot diagrams with 8g-4 crossings, g = 1..13", ok_knot)
check("the doubled diagrams for g = 1..10: no B-loop, lowest coefficient of V is (-1)^g F_(g+1), highest is 1, span V = c - g", ok_both)
check(f"alpha read off the bracket itself for g = 1..6 ({len(ok_bracket)} diagrams)", all(ok_bracket))


# all pairs of triangulations of two m-gons with alternating corners

def triangulations(vs):
    if len(vs) == 2:
        return [frozenset([tuple(vs)])]
    return [A | B | {(vs[0], vs[-1])} for i in range(1, len(vs) - 1)
            for A in triangulations(vs[:i + 1]) for B in triangulations(vs[i:])]


for m in range(3, 9):
    T = triangulations(list(range(m)))
    best = 0
    for Q in T:
        Q = list(Q)
        base = {}
        for a, b in set().union(*T):
            base[a, b] = sum(1 << j for j, (c, d) in enumerate(Q) if (a <= c < b) != (a <= d < b))
        for P in T:                                                 # signed count of the sets of lines whose neighbours are all of Q
            table = {0: 1}
            for line in P:
                new = dict(table)
                for s, v in table.items():
                    new[s | base[line]] = new.get(s | base[line], 0) - v
                table = new
            best = max(best, abs(table.get((1 << len(Q)) - 1, 0)))
    check(f"all {len(T)}^2 pairs of triangulations of two {m}-gons: largest |f| is F_{m} = {FIB[m]}", best == FIB[m])


# the lemmas behind the upper bounds, on lists of reduced graphs and on random reduced graphs

def classes(adj, live):
    X = Y = 0
    while live & ~(X | Y):
        s = live & ~(X | Y)
        front, side = s & -s, 0
        while front:
            if side:
                Y |= front
            else:
                X |= front
            front = union_of(adj[v] for v in range(len(adj)) if front >> v & 1) & live & ~(X | Y)
            side ^= 1
    return X, Y


def union_of(values):
    out = 0
    for v in values:
        out |= v
    return out


def make_reduced(adj):
    live, changed = whole(adj), True
    while changed:
        changed = False
        vs = [v for v in range(len(adj)) if live >> v & 1]
        if any(not adj[v] & live for v in vs):
            return None
        for v, w in itertools.permutations(vs, 2):
            if not adj[w] & live & ~adj[v]:
                live, changed = live & ~(1 << v), True
                break
    return live


def rho(adj, live, X):
    return rank2([adj[v] & live for v in range(len(adj)) if live & X & (1 << v)])


THETA = 1.7
for _ in range(60):                                                 # Newton's method for t^3 = t^2 + 2
    THETA -= (THETA ** 3 - THETA ** 2 - 2) / (3 * THETA ** 2 - 2 * THETA)
GAMMA = 1 - math.log2(THETA)
ETA = 1 - 3 * GAMMA
SEEN = collections.Counter()


def members(s):
    return [v for v in range(s.bit_length()) if s >> v & 1]


def degree(adj, live, v):
    return bin(adj[v] & live).count("1")


def parts_of(adj, live):
    while live:
        part, front = live & -live, live & -live
        while front:
            front = union_of(adj[v] for v in members(front)) & live & ~part
            part |= front
        yield part
        live &= ~part


def reaches(edges, start, goal, avoid):
    """Is there a path from start to goal in this list of pairs that does not meet the point avoid?"""
    seen, todo = {start}, [start]
    while todo:
        p = todo.pop()
        for a, b in edges:
            if avoid not in (a, b) and p in (a, b):
                q = b if p == a else a
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
    return goal in seen


def test_tree(adj, ch, live, X, Y, value, pairs_exist):
    """The tree T_Y and the graph H_Y of a connected reduced graph: the formula for the rank, Lemma on leaves, second step, corollary."""
    r, ys = rho(adj, live, X), members(Y)
    region = lambda p: tuple(ch[y][0] < p < ch[y][1] for y in ys)
    tree = {y: (region(ch[y][0] + .5), region(ch[y][0] - .5)) for y in ys}
    ends = {x: (region(ch[x][0]), region(ch[x][1])) for x in members(X)}
    near = collections.defaultdict(dict)
    for y, (a, b) in tree.items():
        near[a][b] = near[b][a] = y
    assert len(near) == len(ys) + 1
    for x, (a, b) in ends.items():
        assert a != b and sum(1 << y for y, p, q in zip(ys, a, b) if p != q) == adj[x] & live
    group = {p: p for p in near}
    for a, b in ends.values():
        old, new = group[a], group[b]
        group = {p: new if g == old else g for p, g in group.items()}
    assert r == len(near) - len(set(group.values()))
    leaf = {p for p in near if len(near[p]) == 1}
    star = max(len(n) for n in near.values()) == len(ys)
    if star:
        assert pairs_exist and all(degree(adj, live, x) == 2 for x in ends)
        SEEN["trees that are stars"] += 1
    joined = False
    for c in near:
        inner = [p for p in near[c] if p not in leaf]
        around = {c} | {p for p in near[c] if p in leaf}
        if len(inner) == 1 and not star:
            w, es = near[c][inner[0]], [near[c][p] for p in around if p != c]
            if not es:
                continue
            B = sum(1 << x for x, (a, b) in ends.items() if a in around and b in around)
            assert B and all(degree(adj, live, x) == 2 and all(y in es for y in members(adj[x] & live)) for x in members(B))
            assert all(adj[e] & B and not (adj[e] & live & ~B & ~adj[w]) for e in es)
            SEEN["places of case (b)"] += 1
            if all(degree(adj, live, e) >= 3 for e in es):
                single = [e for e in es if degree(adj, B, e) == 1]
                assert single
                for e in single:
                    x = members(adj[e] & B)[0]
                    other = members(adj[x] & live & ~(1 << e))[0]
                    one = live & ~(1 << other) & ~adj[other] & ~(1 << w)
                    two = live & ~(1 << other) & ~(1 << e) & ~adj[e]
                    assert value == -f_fast(adj, one) - f_fast(adj, two)
                    for part in (one, two):
                        assert rho(adj, part, X) <= r - 1
                        assert bin(X & part).count("1") <= len(ends) - 3 and bin(Y & part).count("1") <= len(ys) - 2
                    SEEN["second step"] += 1
        for a, b in ends.values():
            if a in leaf and b in leaf and c in near[a] and c in near[b] and group[c] == group[a]:
                ranks = []
                for p, q in ((a, b), (b, a)):
                    if reaches(ends.values(), c, p, q):
                        ep, eq = near[c][p], near[c][q]
                        part = live & ~(1 << ep) & ~(1 << eq) & ~adj[eq]
                        assert value == -f_fast(adj, live & ~(1 << ep) & ~adj[ep]) - f_fast(adj, part)
                        ranks.append(rho(adj, part, X))
                assert ranks and max(ranks) <= r - 2
                joined = True
                SEEN["places of the corollary"] += 1
    if len(ys) == r and r >= 2:
        assert joined or pairs_exist
        SEEN["graphs with |Y| = r"] += 1


def test_bounds(adj, ch, live):
    """All statements used for the upper bounds, on one reduced graph and on each of its components."""
    X, Y = classes(adj, live)
    r, value = rho(adj, live, X), f_fast(adj, live)
    for side in (X, Y):
        size = bin(side).count("1")
        assert size <= 2 * r - 1 and abs(value) <= 2 ** (ETA * r + GAMMA * size) + 1e-9
        SEEN["classes with 2r-1 vertices"] += size == 2 * r - 1
    for part in parts_of(adj, live):
        if bin(part).count("1") == 2:
            continue
        A, B = X & part, Y & part
        q, here = rho(adj, part, A), f_fast(adj, part)
        assert min(degree(adj, part, v) for v in members(part)) >= 2
        two = [(e, x) for e in members(part) if degree(adj, part, e) == 2 for x in members(adj[e] & part) if degree(adj, part, x) == 2]
        for e, x in two:
            u, e2 = members(adj[e] & part & ~(1 << x))[0], members(adj[x] & part & ~(1 << e))[0]
            one = part & ~(1 << u) & ~adj[u] & ~(1 << e2) & ~adj[e2]
            other = part & ~(1 << u) & ~(1 << x) & ~adj[x]
            assert not adj[u] >> e2 & 1 and here == f_fast(adj, one) - f_fast(adj, other)
            assert rho(adj, one, A) <= q - 2 and rho(adj, other, A) <= q - 1
            side = A if A >> x & 1 else B
            assert bin(side & one).count("1") <= bin(side).count("1") - 3 and bin(side & other).count("1") == bin(side).count("1") - 2
            SEEN["first step"] += 1
        test_tree(adj, ch, part, A, B, here, bool(two))
        test_tree(adj, ch, part, B, A, here, bool(two))
        SEEN["components"] += 1
    return r, abs(value)


exceptions_fib, listed = 0, 0
for r in (2, 3, 4, 5):                                              # all reduced diagrams found by an earlier program
    for line in read("code", "kappa-first", "results", f"T3e_reduced_rank{r}.out").splitlines():
        if line[0] != "#":
            adj, ch = word_graph(line.split(";")[-1].strip())
            s, value = test_bounds(adj, ch, make_reduced(adj))
            listed += 1
            exceptions_fib += value > FIB[s + 1]
tested = collections.Counter()
for _ in range(4000):
    k, lines = random.randint(4, 11), []
    for parity in (0, 1):
        cur = []
        for a in random.sample(list(itertools.combinations(range(k), 2)), k * (k - 1) // 2):
            if all(not (a[0] < b[0] < a[1] < b[1] or b[0] < a[0] < b[1] < a[1]) for b in cur):
                cur.append(a)
        lines += [(2 * a + parity, 2 * b + parity) for a, b in cur if random.random() < .9]
    adj, ch = word_graph(chord_word(lines, 2 * k, False))
    live = make_reduced(adj)
    if live:
        r, value = test_bounds(adj, ch, live)
        tested[r] += 1
        exceptions_fib += value > FIB[r + 1]
print("   random reduced graphs by rank:", dict(sorted(tested.items())))
print("   how often each statement was tested:", dict(SEEN))
check(f"the lemmas and bounds behind the upper bounds on {listed} listed and {sum(tested.values())} random reduced graphs",
      listed > 9000 and sum(tested.values()) > 2000 and min(SEEN.values()) > 0 and len(SEEN) == 8)
check("|f| <= F_(r+1) on all of them", exceptions_fib == 0)
check("the zigzag graphs are reduced and have 2r-1 vertices in each class, r = 1..13",
      all(make_reduced(KNOWN[m]) == whole(KNOWN[m]) and all(bin(c).count("1") == 2 * m - 3 for c in classes(KNOWN[m], whole(KNOWN[m])))
          for m in range(2, 15)))
for m in range(15, 42):
    KNOWN[m] = crossing_graph(*zigzag(m))
check("the zigzag graphs Gamma_m are reduced with 2m-3 vertices in each class, m = 2..41",
      all(make_reduced(KNOWN[m]) == whole(KNOWN[m]) and all(bin(c).count("1") == 2 * m - 3 for c in classes(KNOWN[m], whole(KNOWN[m])))
          for m in range(2, 42)))


def tree_and_groups(adj, ch, live, X, Y):
    """The tree T_Y as {point: {neighbour: edge}}, the ends of the chords in X, and the component of H_Y of each point."""
    ys = members(Y)
    region = lambda p: tuple(ch[y][0] < p < ch[y][1] for y in ys)
    near, ends = collections.defaultdict(dict), {x: (region(ch[x][0]), region(ch[x][1])) for x in members(X)}
    for y in ys:
        a, b = region(ch[y][0] + .5), region(ch[y][0] - .5)
        near[a][b] = near[b][a] = y
    group = {p: p for p in near}
    for a, b in ends.values():
        old, new = group[a], group[b]
        group = {p: new if g == old else g for p, g in group.items()}
    return near, ends, group


def deltas(adj, ch, live, X, Y):
    """The numbers delta(s) in the proof of the bound 2r-1, for all points s."""
    near, ends, group = tree_and_groups(adj, ch, live, X, Y)
    n, p = collections.Counter(), collections.Counter()
    for g in set(group.values()):
        edges = {y for x in ends if group[ends[x][0]] == g for y in members(adj[x] & live)}     # the edges of the tree T_j
        for s in near:
            here = sum(y in edges for y in near[s].values())
            n[s] += here > 0
            p[s] += here == 2 and group[s] != g
    return [n[s] - p[s] - 1 for s in near]


def star_of_triangles(b, t):
    """A graph for which delta = -1 occurs (construction of referee O): b branches at one point, each with two groups of t leaves."""
    n, lines, word = 2 * t * b, [], []
    for g in range(2 * b):
        q = [g * t + i for i in range(t)]
        lines += list(zip(q, q[1:])) + [(q[0], q[-1])]
    for i in range(b):
        lines.append(tuple(sorted((2 * t * i + 2 * t - 1, 2 * t * (i + 1) % n))))
    for p in range(n):
        if p % (2 * t) == 0:
            word.append((0, p // (2 * t), 0))
        at = sorted((a for a in lines if a[1] == p), key=lambda a: -a[0]) + sorted((a for a in lines if a[0] == p), key=lambda a: -a[1])
        word += [(1, p, 0)] + [(2,) + a for a in at] + [(1, p, 0)]
        if p % (2 * t) == 2 * t - 1:
            word.append((0, p // (2 * t), 0))
    return word


adj, ch = word_graph(star_of_triangles(3, 3))
X, Y = classes(adj, whole(adj))
r, _ = test_bounds(adj, ch, whole(adj))
both = [deltas(adj, ch, whole(adj), *s) for s in ((X, Y), (Y, X))]
print("   the graph with delta = -1:", len(adj), "vertices, rank", r, "| smallest delta and sum for the two trees:", [(min(d), sum(d)) for d in both])
check("a reduced graph with 42 vertices for which delta = -1 occurs; the sum of delta is not negative",
      len(adj) == 42 and make_reduced(adj) == whole(adj) and min(map(min, both)) == -1 and min(map(sum, both)) >= 0)

# the corollary on the Fibonacci step, for graphs which need not be reduced or connected
places, unreduced, small, ok = 0, 0, [], True
for turn_ in range(4000):
    k, lines = random.randint(4, 8), []
    for parity in (0, 1):
        cur = []
        for a in random.sample(list(itertools.combinations(range(k), 2)), k * (k - 1) // 2):
            if all(not (a[0] < b[0] < a[1] < b[1] or b[0] < a[0] < b[1] < a[1]) for b in cur):
                cur.append(a)
        lines += [(2 * a + parity, 2 * b + parity) for a, b in cur if random.random() < .8]
    word = [(lines[i][0] % 2,) + lines[i] for i, _ in chord_word(lines, 2 * k, False)]
    adj, ch = word_graph(word)
    if turn_ % 2:                                                   # every second graph is made reduced
        keep = make_reduced(adj)
        word = [c for c in word if keep and keep >> sorted(set(word)).index(c) & 1]
        adj, ch = word_graph(word)
    if not adj or not all(adj):
        continue
    live = whole(adj)
    X = sum(1 << i for i, c in enumerate(sorted(set(word))) if c[0] == 0)
    value, reduced = f_fast(adj, live), make_reduced(adj) == live
    for A, B in ((X, live & ~X), (live & ~X, X)):
        r = rho(adj, live, A)
        near, ends, group = tree_and_groups(adj, ch, live, A, B)
        for a, b in ends.values():
            if len(near[a]) == len(near[b]) == 1 and list(near[a]) == list(near[b]):
                c = next(iter(near[a]))
                if group[c] == group[a]:
                    pairs = [(near[c][p], near[c][q]) for p, q in ((a, b), (b, a)) if reaches(ends.values(), c, p, q)]
                    ok &= bool(pairs) and r >= 2 and abs(value) <= FIB[r + 1]
                    for ep, eq in pairs:
                        part = live & ~(1 << ep) & ~(1 << eq) & ~adj[eq]
                        ok &= value == -f_fast(adj, live & ~(1 << ep) & ~adj[ep]) - f_fast(adj, part) and rho(adj, part, A) <= r - 2
                    places += 1
                    unreduced += not reduced
        if reduced and bin(B).count("1") == r:
            small.append((word, r, B == X))
unions = 0
for (v, r, a), (w, s, b) in itertools.islice(itertools.combinations(small, 2), 2000):
    if a == b:
        adj, _ = word_graph([(0,) + c for c in v] + [(1,) + c for c in w])
        ok &= make_reduced(adj) == whole(adj) and abs(f_fast(adj, whole(adj))) <= FIB[r + s + 1]
        unions += 1
print(f"   places of the corollary: {places}, of which in graphs that are not reduced: {unreduced}; graphs with |Y| = r and two parts: {unions}")
check("the corollary on the Fibonacci step, without the hypotheses 'reduced' in (1) and 'connected' in (1) and (2)", ok and unreduced > 100 and unions > 20)
half = lambda r: THETA ** (r + 1) / 2
check(f"theta = {THETA:.7f}: digits in the text, factors of the two steps are 1, 89*2^(r-10) is better for r = 11, 12, 13 only",
      str(THETA).startswith("1.69562") and THETA < 1.6957 and f"{GAMMA:.6f}".startswith("0.238") and f"{ETA:.6f}".startswith("0.285")
      and abs(2 * 2 ** (-ETA - 3 * GAMMA) - 1) < 1e-12 and abs(2 ** (-2 * ETA - 3 * GAMMA) + 2 ** (-ETA - 2 * GAMMA) - 1) < 1e-12
      and [r for r in range(13, 200) if 233 * 2 ** (r - 12) < half(r)] == [13, 14, 15, 16])

# splits
ok = True
for _ in range(2000):
    parts = []
    for _ in range(2):
        n = random.randint(3, 7)                                    # vertex 0 is the marker
        a = [0] * n
        for i, j in itertools.combinations(range(n), 2):
            if random.random() < .5:
                a[i] |= 1 << j
                a[j] |= 1 << i
        parts.append(a)
    (g, h), n = parts, len(parts[0])
    joined = [x & ~1 | (h[0] << n if x & 1 else 0) for x in g] + [(x & ~1) << n | (g[0] if x & 1 else 0) for x in h]
    live = whole(joined) & ~1 & ~(1 << n)
    a, b = zip(*((f_fast(x, whole(x) & ~1), f_fast(x, whole(x) & ~1 & ~x[0])) for x in parts))
    ok &= f_fast(joined, live) == a[0] * b[1] + b[0] * a[1] - b[0] * b[1]
check("formula for f of a graph with a split, 2000 random cases", ok)
corner = lambda r: [(FIB[r + 1], FIB[r]), (FIB[r + 1], 0), (FIB[r - 1], -FIB[r])]
check("maximum at the corners of the hexagons is F_(s+t) for 2 <= s, t <= 25",
      all(max(abs(a * d + b * c - b * d) for a, b in corner(s) for c, d in corner(t)) == FIB[s + t]
          for s in range(2, 26) for t in range(2, 26)))

# the lists of the two Rust programs (folder code); the runs for r = 5 and 6 are not repeated here


def canonical(adj):
    """Canonical form: refine a colouring by neighbours, then single out each vertex of the first large cell."""
    n = len(adj)
    nb = [[j for j in range(n) if adj[i] >> j & 1] for i in range(n)]

    def go(c):
        while True:
            key = [(c[i], tuple(sorted(c[j] for j in nb[i]))) for i in range(n)]
            number = {k: i for i, k in enumerate(sorted(set(key)))}
            d = [number[k] for k in key]
            if len(number) == len(set(c)):
                break
            c = d
        cells = collections.defaultdict(list)
        for i, x in enumerate(d):
            cells[x].append(i)
        big = [x for x in sorted(cells) if len(cells[x]) > 1]
        if not big:
            return tuple(sorted((min(d[i], d[j]), max(d[i], d[j])) for i in range(n) for j in nb[i] if i < j))
        return min(go([2 * y + (i == v) for i, y in enumerate(d)]) for v in cells[big[0]])
    return n, go([0] * n)


def matchings(places):
    if not places:
        yield ()
    for i in range(1, len(places)):
        for rest in matchings(places[1:i] + places[i + 1:]):
            yield ((places[0], places[i]),) + rest


five = set()
for match in matchings(tuple(range(10))):
    word = [0] * 10
    for i, pair in enumerate(match):
        word[pair[0]] = word[pair[1]] = i
    five.add(canonical(word_graph(word)[0]))
every = set()
for s in range(1 << 10):
    adj = [0] * 5
    for k, (i, j) in enumerate(itertools.combinations(range(5), 2)):
        if s >> k & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    every.add(canonical(adj))
check(f"every graph with five vertices is a circle graph ({len(every)} graphs, all chord diagrams with five chords)", five == every and len(every) == 34)

COUNTS = {}
for r in range(2, 7):
    for which, name in (("first", f"T3c_kappa_rank{r}.out"), ("second", f"T3d_rank{r}.out")):
        text = read("code", "kappa-" + which, "results", name)
        graphs = []
        for line in text.splitlines():
            if line[0] != "#":
                edges = [tuple(map(int, e)) for e in re.findall(r"\((\d+), (\d+)\)", line)]
                cuts = edge_cuts(edges, r + 1)
                chosen = [cuts[int(k) - 1] for k in re.search(r"; \[([\d, ]+)\]", line).group(1).split(",")]
                value = int(line.split()[1 if which == "first" else 0])
                if abs(value) == FIB[r + 1]:
                    adj = cut_graph(edges, chosen)
                    graphs.append(f_fast(adj, whole(adj)) == value and naji(adj) and canonical(adj) == canonical(KNOWN[r + 1]))
        largest = max(int(v) for v in re.findall(r"\((\d+), \d+\)", text[text.index("# distribution"):]))
        COUNTS[r, which] = int(re.search(r"nodes (\d+)", text[text.index("# rank"):]).group(1))
        check(f"{which} program, r = {r}: largest |f| {largest}, {len(graphs)} entries reach it, all isomorphic to the zigzag graph",
              largest == FIB[r + 1] and graphs and all(graphs))
print("   sets of cuts examined:", COUNTS)

# r = 7: the outputs of programs A and B (folder code); the searches are not repeated here
SEVEN = ("code",)
merge = read(*SEVEN, "kappa-seven-A", "results", "merge-rank7.txt")
check("program A, r = 7: the merge file ends with COMPLETE and has 9,041 of 9,041 parts",
      merge.strip().splitlines()[-1].startswith("COMPLETE") and "9041 of 9041 parts are present, 0 missing, 0 more than once" in merge)


def part_lines(folder, name, files=tuple(f"kappa-rank7-p{p}.txt" for p in range(6))):
    out = {}
    for file in files:
        for line in read(*SEVEN, folder, name, file).splitlines():
            m = re.fullmatch(r"rank7 (\d+) cases (\d+) largest (\d+) seconds ([\d.]+) graphs (.*) end", line)
            assert m and int(m[1]) not in out
            out[int(m[1])] = (int(m[2]), m[5])
    return out


partsA, partsN = part_lines("kappa-seven-A", "results"), part_lines("kappa-seven-A-naji", "results-rank7")
check("every part number from 0 to 9,040 occurs once in both runs, and both print the same graphs in each part",
      sorted(partsA) == sorted(partsN) == list(range(9041)) and all(partsA[p][1] == partsN[p][1] for p in partsA))
partsC = part_lines("kappa-seven-A", "results-corrected", ("parts-rank7.txt",))
again = read(*SEVEN, "kappa-seven-A", "results-corrected", "merge-rank7.txt")
check("corrected program A, r = 7: all 9,041 parts, the same graphs in each part as the first run, the same number of sets in each part as the version with Naji's equations",
      sorted(partsC) == list(range(9041)) and all(partsC[p][1] == partsA[p][1] and partsC[p] == partsN[p] for p in partsC)
      and again.strip().splitlines()[-1].startswith("COMPLETE") and f"cases examined: {sum(c for c, _ in partsC.values())};" in again)
examined = [sum(c for c, _ in q.values()) for q in (partsA, partsN)]


def by_value(graphs):
    """Isomorphism classes, by |f|. f is computed again for every graph."""
    out = collections.defaultdict(set)
    for adj, value in graphs:
        assert f_fast(adj, whole(adj)) == value
        out[abs(value)].add(canonical(adj))
    return out


def graphs_A():
    for _, text in partsA.values():
        for item in text.split(" | ")[1:]:
            adj, _ = word_graph(item.split(" ; ")[2].strip())       # the graph comes from the chord word alone
            yield adj, int(item.split()[0])


def graphs_B():
    for line in read(*SEVEN, "kappa-seven-B", "N_second_rank7_graphs.txt").splitlines():
        if line.startswith("F "):
            value, k, d, *cuts = map(int, line.split()[1:])
            assert len(cuts) == d
            yield cut_graph([None] * k, cuts), value


word = re.search(r"^ +-21 .* ; .* ; (\S+) ", merge, re.M).group(1)
adj, _ = word_graph(word)
X, Y = classes(adj, whole(adj))
check("the graph with |f| = 21, from its chord word: 13 + 13 vertices, rank 7, reduced, f = -21, isomorphic to the zigzag graph Gamma_8",
      [bin(X).count("1"), bin(Y).count("1")] == [13, 13] and rho(adj, whole(adj), X) == 7 and make_reduced(adj) == whole(adj)
      and f_fast(adj, whole(adj)) == -21 and canonical(adj) == canonical(KNOWN[8]))
classA, classB = by_value(graphs_A()), by_value(graphs_B())
print("   classes by |f|:", {v: len(c) for v, c in sorted(classA.items())})
check("programs A and B, r = 7: the same 28 classes, numbers as in the text, only Gamma_8 with |f| = 21",
      classA == classB and [(v, len(c)) for v, c in sorted(classA.items())] == [(14, 8), (15, 9), (16, 6), (17, 2), (18, 1), (19, 1), (21, 1)]
      and classA[21] == {canonical(KNOWN[8])})
tests = read(*SEVEN, "kappa-seven-B", "N_tests.txt")
last = re.search(r"second7.txt: (\d+) tasks \((\d+) different\), (\d+) cases.*largest \|f\| (\d+)", tests)
check("program B, r = 7: 951,401 different tasks, largest |f| 21 (read from its log)", last.group(1, 2, 4) == ("951401", "951401", "21"))
check("rules tested for r = 4, 5, 6: 15, 145, 2145 classes and no difference (read from the log)",
      all(tests.count(f" {n} classes; by |f|: {z}:") == 3 for n, z in ((15, "0"), (145, "0"), (2145, "0")))
      and not re.search(r": [1-9]\d* classes only in the first|, [1-9]\d* only in the second", tests))
three = read(*SEVEN, "kappa-seven-B", "O_programB_rank3.txt").splitlines()
check("program B, r = 3: 22 different tasks, largest |f| 3 (read from the output of referee O)",
      sorted(int(x.split()[1]) for x in three if x[0] == "T") == list(range(22)) and max(int(x.split()[5]) for x in three if x[0] == "T") == 3)
free = read(*SEVEN, "rule-test", "O_list.txt")
check("the program without the rules (i) to (vii) finds 15 and 145 classes for r = 4 and 5 (read from its output)",
      re.findall(r"rank (\d): .*?(\d+) isomorphism classes", free) == [("3", "3"), ("4", "15"), ("5", "145")])
print("   sets of cuts examined for r = 7:", examined, int(last.group(3)))
NUMBERS += examined + [int(last.group(3)), 9041]
shares = lambda counter: "$" + ",".join(str(c) for _, c in sorted(counter.items())) + "$ graphs with $|f|=" + ",".join(str(v) for v in sorted(counter)) + "$"
SAYS.append((f"the same ${sum(map(len, classA.values()))}$ reduced graphs with $\\rho\\le7$ and $|f|>13$, namely " + shares({v: len(c) for v, c in classA.items()}), 1))
planar = read(*SEVEN, "kappa-seven-A", "data", "graphs_7.txt").split()
SAYS.append((f"the $2{{,}}{len(set(planar)) - 2000}$ planar graphs $H$ with $8$ points", 1))


def simple_graphs(n):
    """Numbers of simple graphs with n points up to isomorphism, by the number of edges (Burnside's lemma)."""
    total = collections.Counter()
    for p in itertools.permutations(range(n)):
        seen, term = set(), collections.Counter({0: 1})
        for e in itertools.combinations(range(n), 2):
            if e not in seen:
                size, x = 0, e
                while x not in seen:
                    seen.add(x)
                    size, x = size + 1, tuple(sorted((p[x[0]], p[x[1]])))
                term += collections.Counter({k + size: c for k, c in term.items()})
        total += term
    return {k: c // math.factorial(n) for k, c in total.items()}


def connected_graph_numbers(n):
    """The same for connected graphs with 1..n points: all graphs are multisets of connected ones."""
    built, out = {(0, 0): 1}, {}                                    # graphs all of whose components have fewer than m points
    for m in range(1, n + 1):
        every = simple_graphs(m)
        new = {k: c - built.get((m, k), 0) for k, c in every.items()}
        out[m] = {k: c for k, c in new.items() if c}
        for k, c in out[m].items():
            grown = collections.Counter()
            for (p, q), old in built.items():
                for times in range((n - p) // m + 1):
                    grown[p + times * m, q + times * k] += old * math.comb(c + times - 1, times)
            built = grown
    return out


eight = connected_graph_numbers(8)[8]
some = sum(c for k, c in eight.items() if k <= 18)
check("connected simple graphs with 8 points: 11,117 in all, 10,283 with at most 18 edges", (sum(eight.values()), some) == (11117, 10283))
SAYS.append((f"all $10{{,}}{some - 10000}$ connected simple graphs $H$ with $8$ points and at most $18$ edges", 1))
BLOCKS["kappa"] = "\n".join([
    "$r$ & " + " & ".join(str(r) for r in range(3, 14)) + "\\\\\n\\hline",
    "$\\kappa(r)$ & " + " & ".join(str(FIB[r + 1]) for r in range(3, 14)) + "\\\\",
    "$\\lfloor\\frac12\\theta^{r+1}\\rfloor$ (Theorem~\\ref{thm:exp}) & " + " & ".join(str(int(half(r))) for r in range(3, 14)) + "\\\\",
    "$\\lfloor\\frac{1677}{2104}(1.677)^r\\rfloor$ (Theorem~\\ref{thm:better}) & " + " & ".join(str(1677 * 1677 ** r // (2104 * 1000 ** r)) for r in range(3, 14)) + "\\\\",
    "$2\\kappa(r-1)$ (Theorem~\\ref{thm:double}) & " + " & ".join(str(2 * FIB[r]) for r in range(3, 14)) + "\\\\",
    "$F_{r+1}$ (Proposition~\\ref{prop:zigzag}) & " + " & ".join(str(FIB[r + 1]) for r in range(3, 14)) + "\\\\"])
NUMBERS += [COUNTS[r, w] for r in (5, 6) for w in ("first", "second")]

# programs C, D and E: complete runs for r = 2..7, and the stored outputs for r = 8 and 9
print("   programs C, D and E")
LC, LD = ("code", "kappa-list-C"), ("code", "kappa-list-D")
LE = ("code", "kappa-list-E")
WORK = tempfile.mkdtemp()
at = lambda name: os.path.join(WORK, name)
for folder, source, name in ((LC, "Q_list.cpp", "C"), (LD, "R_polygon.cpp", "D"), (LD, "R_convert.cpp", "convert"), (LE, "S_gen.cpp", "E")):
    subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", os.path.join(ROOT, *folder, source), "-o", at(name)], check=True)


def run_all(jobs):
    """Run commands, three at a time; returns their outputs and what they wrote to stderr."""
    out = []
    for i in range(0, len(jobs), 3):
        group = []
        for k, job in enumerate(jobs[i:i + 3]):                     # files, so that no pipe can fill up
            files = open(at(f"out{i + k}"), "w+"), open(at(f"err{i + k}"), "w+")
            group.append((subprocess.Popen(["nice", "-n", "19"] + job, stdout=files[0], stderr=files[1]), files))
        for q, files in group:
            assert q.wait() == 0
            for f in files:
                f.seek(0)
            out.append(tuple(f.read() for f in files))
            for f in files:
                f.close()
    return "".join(a for a, _ in out), "".join(b for _, b in out)


def converted(text):
    """The list of program C in the form in which program D prints its graphs; the converter also computes f and the rank again."""
    open(at("list"), "w").write(text)
    q = subprocess.run([at("convert"), "q", at("list")], capture_output=True, text=True, check=True)
    assert " 0 with a wrong entry" in q.stderr
    return q.stdout


def keys(text):                                                     # rank, |f|, canonical form; the class sizes of a graph with several components are not unique
    return {(a[0], a[3], a[4]) for a in map(str.split, text.splitlines())}


def sizes(log):
    """Largest |f| for each rank and pair of class sizes."""
    out = {}
    for r, m, n, v in re.findall(r"^sizes (\d+) (\d+) (\d+) \w+ \d+ largest (\d+)$", log, re.M):
        out[int(r), int(m), int(n)] = max(int(v), out.get((int(r), int(m), int(n)), 0))
    return out


def counted(log):
    """Number of sets X and largest |f| for each rank and pair of class sizes, added up over the parts (programs D and E)."""
    out = {}
    for r, m, n, k, v in re.findall(r"^sizes (\d+) (\d+) (\d+) (?:found )?(\d+) largest (\d+)$", log, re.M):
        k0, v0 = out.get((int(r), int(m), int(n)), (0, 0))
        out[int(r), int(m), int(n)] = k0 + int(k), max(v0, int(v))
    return out


def limited(table, r, s):
    """m(r, s) by the lemma on lists; the value in the list must exceed kappa(r-1), so that it is exact."""
    v = max(x for (q, a, b), x in table.items() if q == r and min(a, b) <= s)
    assert v > FIB[r]
    return v


LARGEST, NUMBER = {}, {}
for r in range(2, 8):
    c, clog = run_all([[at("C"), str(r), str(2 * r - 1), str(i), "3"] for i in range(3)])
    d, dlog = run_all([[at("D"), str(r), str(n)] for n in range(r, 2 * r)])
    e, elog = run_all([[at("E"), "fast", str(r), str(n), "0", "0", "1"] for n in range(r, 2 * r)])
    a, b, e = keys(converted(c)), keys(d), keys(converted(e))
    NUMBER[r] = len(a)
    LARGEST.update(sizes(clog))
    if r < 5:
        second, slog = run_all([[at("E"), "brute", str(r), str(n), "0", "0", "1"] for n in range(r, 2 * r + 1)])
        check(f"program E in its second mode, r = {r}, smaller class {r} to {2 * r}: the same {len(a)} graphs", keys(converted(second)) == a and counted(slog) == counted(dlog))
    if r == 6:
        pairs = collections.defaultdict(set)
        for x in map(str.split, d.splitlines()):
            pairs[x[4]].add((x[1], x[2]))
        print("   r = 6, graphs which occur with two pairs of class sizes:", [sorted(x) for x in pairs.values() if len(x) > 1])
    check(f"programs C, D and E, r = {r}: complete runs, the same {len(a)} graphs, the same largest |f| for each pair of sizes, largest {max(int(x[1]) for x in a)}",
          a == b == e and sizes(clog) == sizes(dlog) and counted(dlog) == counted(elog) and max(int(x[1]) for x in a) == FIB[r + 1])
check("the numbers of graphs for r = 2..7 are 1, 3, 15, 145, 2145 and 43,032", list(NUMBER.values()) == [1, 3, 15, 145, 2145, 43032])


def graphs_C(text):
    for line in text.splitlines():
        r, m, n, f, *rows = map(int, line.split())
        assert len(rows) == n
        yield (r, m, n, f), [sum(1 << (m + i) for i, x in enumerate(rows) if x >> e & 1) for e in range(m)] + rows


def graphs_D(text):
    for line in text.splitlines():
        *head, form = line.split()
        yield tuple(map(int, head)), [int(x, 16) for x in form.split(",") if x]


def sound(graphs):
    """Class sizes, rank, f, reduced, at least two neighbours: all computed again. Returns {canonical form: (sizes, |f|)}."""
    out = {}
    for (r, m, n, f), adj in graphs:
        live = whole(adj)
        X, Y = classes(adj, live)
        assert sorted((bin(X).count("1"), bin(Y).count("1"))) == [m, n] and rho(adj, live, X) == r and abs(f_fast(adj, live)) == f
        assert make_reduced(adj) == live and min(bin(x).count("1") for x in adj) >= 2
        out[canonical(adj)] = ((m, n), f)
    return out


C8, C9 = read(*LC, "Q_list_rank8_from22.txt"), read(*LC, "Q_list_rank9_smaller16_from35.txt")
D8, D9 = read(*LD, "R_polygon_rank8_from22.txt"), read(*LD, "R_polygon_rank9_from35.txt")
logC8, logC9, logD = read(*LC, "Q_list_rank8.log"), read(*LC, "Q_list_rank9_smaller16.log"), read(*LD, "R_polygon_ranks8_9.log")
partsC = lambda log: collections.Counter(re.findall(r"^rank (\d), (\d+) edges in T, \d+ trees, part (\d+) of 64:", log, re.M))
partsD = collections.Counter(re.findall(r"^rank (\d), (\d+) chords in Y, \d+ matchings, part (\d+) of (\d+):", logD, re.M))
check("program C, stored logs: every part once, for r = 8 with 8 to 15 edges and for r = 9 with 16 edges",
      partsC(logC8) == collections.Counter(("8", str(m), str(p)) for m in range(8, 16) for p in range(64))
      and partsC(logC9) == collections.Counter(("9", "16", str(p)) for p in range(64)))
check("program D, stored log: every part once, for r = 8 with 8 to 15 chords and for r = 9 with 9 to 17 chords",
      all(sorted(int(p) for (q, m, p, k), c in partsD.items() for _ in range(c) if (q, m) == (str(r), str(n))) ==
          list(range(max([int(k) for q, m, _, k in partsD if (q, m) == (str(r), str(n))], default=1))) for r in (8, 9) for n in range(r, 2 * r)))
c8, c9, d8, d9 = sound(graphs_C(C8)), sound(graphs_C(C9)), sound(graphs_D(D8)), sound(graphs_D(D9))
check("all stored graphs for r = 8 and 9: sizes, rank, f, reduced, two neighbours at each vertex (a wrong entry stops the script)", True)
check("r = 8: C and D have the same 64 graphs with |f| >= 22, largest 34, only Gamma_9 reaches it",
      c8 == d8 and len(c8) == 64 and min(f for _, f in c8.values()) == 22 and max(f for _, f in c8.values()) == 34
      and [g for g, (_, f) in c8.items() if f == 34] == [canonical(KNOWN[9])])
d16 = {g: x for g, x in d9.items() if x[0][0] == 16}
print("   r = 9, |f|: number of graphs", dict(sorted(collections.Counter(f for _, f in d9.values()).items())), "| smaller class 16:", sorted(f for _, f in d16.values()))
check("r = 9, smaller class 16: C and D have the same 7 graphs with |f| >= 35, largest 42", c9 == d16 and len(c9) == 7 and max(f for _, f in c9.values()) == 42)
check("r = 9, program D: 155 graphs with |f| >= 35, 148 of them with sizes 17, 17; largest 55, then 50; only Gamma_10 reaches 55",
      len(d9) == 155 and sum(x[0] == (17, 17) for x in d9.values()) == 148 and sorted(f for _, f in d9.values())[-2:] == [50, 55]
      and [g for g, (_, f) in d9.items() if f == 55] == [canonical(KNOWN[10])])
tabC8, tabC9, tabD = sizes(logC8), sizes(logC9), sizes(logD)
LARGEST.update(tabD)
check("largest |f| for each pair of sizes, r = 8 (all) and r = 9 (smaller class 16): the same in the logs of C and D",
      tabC8 == {k: v for k, v in tabD.items() if k[0] == 8} and tabC9 == {k: v for k, v in tabD.items() if k[:2] == (9, 16)})
check("r = 9, smaller class at most 15: largest 34 in the log of D", max(v for k, v in tabD.items() if k[0] == 9 and k[1] <= 15) == 34)
stored_sizes = {tuple(map(int, x.split()[:3])): int(x.split()[3]) for x in read(*LC, "Q_largest_by_sizes.txt").splitlines()}
check("the table Q_largest_by_sizes.txt: the largest |f| for each pair of class sizes, r = 3..8, as in the complete runs",
      stored_sizes == {k: v for k, v in LARGEST.items() if 3 <= k[0] <= 8})
SAYS.append((f"They found the same ${len(d9)}$ graphs with $|f|\\ge35$", 1))
E8, E9, logE8, logE9 = (read(*LE, x) for x in ("E_rank8_from22.txt", "S_gen_rank9_from35.txt", "E_rank8.log", "S_gen_rank9.log"))
partsE = lambda log: collections.Counter(re.findall(r"^done R (\d) N (\d+) part (\d+)/(\d+) ", log, re.M))
check("program E, stored logs: every part once, for r = 8 with 8 to 15 chords and for r = 9 with 9 to 17 chords (144 parts)",
      partsE(logE8) == collections.Counter(("8", str(n), str(p), "8") for n in range(8, 16) for p in range(8))
      and partsE(logE9) == collections.Counter(("9", str(n), str(p), "16") for n in range(9, 18) for p in range(16)))
e8, e9 = sound(graphs_C(E8)), sound(graphs_C(E9))                    # the lists of E have the form of those of C
check("r = 8 and 9: program E has the same 64 and 155 graphs as D", e8 == d8 and e9 == d9 and (len(e8), len(e9)) == (64, 155))
check("r = 8 and 9: the same largest |f| and the same number of sets X for each pair of sizes in the logs of D and E",
      counted(logD) == {**counted(logE8), **counted(logE9)})
check("r = 9, smaller class at most 15: largest 34 in the log of E", max(v for k, v in sizes(logD).items() if k[0] == 9 and k[1] <= 15)
      == max(v for k, (_, v) in counted(logE9).items() if k[1] <= 15) == 34)
seven = sound(((7, *sorted(bin(c).count("1") for c in classes(adj, whole(adj))), abs(v)), adj) for adj, v in graphs_A())
check("m(7, 12) = 16 also from the graphs of programs A and B", max(f for (m, _), f in seven.values() if m <= 12) == 16)
fromC = sound((x, adj) for x, adj in graphs_C(c) if x[3] >= 14)      # c: the list of program C for r = 7
check("r = 7: the graphs with |f| >= 14 in the list of C are the 28 graphs of programs A and B", len(seven) == 28 and set(seven) == set(fromC))
SMALL = [1, 1, 1, 2, 2, 3, 4, 5]
LIMIT = {r: limited(LARGEST, r - 1, 2 * r - 4) for r in range(6, 11)}
print("   m(r-1, 2r-4):", LIMIT)
union = lambda g, h: list(g) + [x << len(g) for x in h]
ok = True
for r in range(4, 11):                                              # the hexagon and Gamma_(r-2)
    adj = union(KNOWN[3], KNOWN[r - 2])
    live = whole(adj)
    X, Y = classes(adj, live)
    ok = ok and rho(adj, live, X) == r - 1 and sorted((bin(X).count("1"), bin(Y).count("1"))) == [2 * r - 4] * 2 and abs(f_fast(adj, live)) == 2 * FIB[r - 2]
check("hexagon and Gamma_(r-2), r = 4..10: rank r-1, both classes 2r-4, |f| = 2F_(r-2)", ok)
check("m(r-1, 2r-4) = 2F_(r-2) for r = 4..10, not for r = 3; 4F_(r-2) <= F_(r+1) for r = 4..55",
      all((LIMIT[r] if r > 5 else SMALL[2 * r - 4]) == 2 * FIB[r - 2] for r in range(4, 11)) and SMALL[2] != 2 * FIB[1]
      and all(4 * FIB[r - 2] <= FIB[r + 1] for r in range(4, 56)))
edge = [2, 1]
check("an edge, a hexagon and two hexagons attain m(2, 2) = 1, m(3, 4) = 2 and m(4, 6) = 4",
      [(rho(g, whole(g), classes(g, whole(g))[0]), len(g) // 2, abs(f_fast(g, whole(g)))) for g in (edge, KNOWN[3], union(KNOWN[3], KNOWN[3]))]
      == [(1, 1, 1), (2, 3, 2), (4, 6, 4)] and SMALL[2:7:2] == [1, 2, 4])
check("the bound max(kappa(r-1) + kappa(r-2), 2m(r-1, 2r-4)) is F_(r+1) for r = 3..10",
      all(max(FIB[r] + FIB[r - 1], 2 * (LIMIT[r] if r > 5 else SMALL[2 * r - 4])) == FIB[r + 1] for r in range(3, 11)))

# the bound for a class with at most seven vertices
ok = (SMALL == sorted(SMALL) and all(SMALL[a] * SMALL[b] <= SMALL[a + b] for a in range(8) for b in range(8 - a))
      and all(2 * SMALL[n - 3] <= SMALL[n] and SMALL[n - 3] + SMALL[n - 2] <= SMALL[n] for n in range(3, 8))
      and all(SMALL[n - 4] + SMALL[n - 2] <= SMALL[n] for n in range(4, 8)))
reached = [0] * 8
for _ in range(20000):
    n = random.randint(1, 7)
    order, stack, mate = [0] * n + [1] * n, [], {}
    while True:                                                     # a random system of n disjoint chords inside the circle
        random.shuffle(order)
        if all(order[:i].count(0) >= order[:i].count(1) for i in range(2 * n + 1)):
            break
    for i, c in enumerate(order):
        if c:
            mate[stack.pop()] = i
        else:
            stack.append(i)
    outside = []                                                    # and disjoint chords outside; arc i follows end i
    for a in random.sample(list(itertools.combinations(range(2 * n), 2)), n * (2 * n - 1)):
        if all(not (a[0] < b[0] < a[1] < b[1] or b[0] < a[0] < b[1] < a[1]) for b in outside):
            outside.append(a)
    rows = [sum(1 << i for i, (p, q) in enumerate(mate.items()) if (a < p <= b) != (a < q <= b)) for a, b in outside]
    rows = [x for x in rows if bin(x).count("1") > 1 and random.random() < .8] or [1]
    adj = [sum(1 << (n + j) for j, x in enumerate(rows) if x >> i & 1) for i in range(n)] + rows
    reached[n] = max(reached[n], abs(f_fast(adj, whole(adj))))
print("   largest |f| found for |X| = 1..7 on 20,000 random graphs:", reached[1:], "bounds:", SMALL[1:])
listed = [max([v for (_, a, b), v in LARGEST.items() if n in (a, b)], default=0) for n in range(8)]
print("   the same in the lists for r = 2..9:", listed[1:])
check("the inequalities for the bounds 1,1,1,2,2,3,4,5; no random graph and no listed graph above them; the listed graphs reach them for |X| = 5, 6, 7",
      ok and all(max(a, c) <= b for a, b, c in zip(reached, SMALL, listed)) and reached[3] == 2 and listed[5:] == SMALL[5:])
trees = re.search(r"^rank 9, 16 edges in T, (\d+) trees", logC9, re.M).group(1)
NUMBERS += [NUMBER[7], int(trees)]
SOURCES = {6: "C, D, E", 7: "C, D, E", 8: "A, B, C, D, E", 9: "C, D, E", 10: "C, D, E"}

# ranks 9 to 13: the version of C with two more conditions, E with larger arrays, and the extension programs F and G
print("   ranks 9 to 13: direct searches with programs C and E, extension with programs F and G")
LX = ("code", "kappa-extend")
logF9, logF10, logE10 = read(*LC, "Q2_rank9.log"), read(*LC, "Q2_rank10_17_18_19.log"), read(*LE, "W_rank10_10to18.log")
partsF = lambda log: collections.Counter(re.findall(r"^rank (\d+), (\d+) edges in T, \d+ trees(?: \(\d+ searched\))?, part (\d+) of (\d+):", log, re.M))
sizesF = lambda log: sizes(re.sub(r" hits ", " found ", log))
partsW = collections.Counter(re.findall(r"^done R (\d+) N (\d+) part (\d+)/(\d+) ", logE10, re.M))
number = {**{n: 10 for n in range(10, 17)}, 17: 20, 18: 40}
check("program C, rank 9: every part once for 9 to 17 edges (64 parts each); the same largest |f| for each pair of sizes as D and E",
      partsF(logF9) == collections.Counter(("9", str(n), str(p), "64") for n in range(9, 18) for p in range(64))
      and sizesF(logF9) == {k: v for k, v in tabD.items() if k[0] == 9})
check("program C, rank 10: every part once for 17 and 18 edges (512 parts) and for 19 edges",
      all([int(p) for (q, n, p, k) in sorted(partsF(logF10), key=lambda x: int(x[2])) if n == str(m) for _ in range(partsF(logF10)[q, n, p, k])] == list(range(512))
          for m in (17, 18)) and len({k for (q, n, p, k) in partsF(logF10) if n == "19"}) == 1
      and sorted(int(p) for (q, n, p, k), c in partsF(logF10).items() if n == "19" for _ in range(c)) == list(range(int(next(k for (q, n, p, k) in partsF(logF10) if n == "19")))))
check("program E, rank 10: every part once for 10 to 18 chords",
      partsW == collections.Counter(("10", str(n), str(p), str(k)) for n, k in number.items() for p in range(k)))
ten = {k: v for k, (_, v) in counted(logE10).items()}
tenC = sizesF(logF10)
check("rank 10, smaller class 17 and 18: the same largest |f| for each pair of sizes in the logs of C and E", {k: v for k, v in tenC.items() if k[1] < 19} == {k: v for k, v in ten.items() if k[1] in (17, 18)})
check("rank 10, classes 19, 19: largest |f| 89 in the log of C", {k: v for k, v in tenC.items() if k[1] == 19} == {(10, 19, 19): 89})
ALL = {**LARGEST, **ten, (10, 19, 19): 89}


def top(r, p, q):
    """m(r; p, q) from the lists for ranks up to 10."""
    assert r <= 10
    return max([1] + [v for (k, a, b), v in ALL.items() if k <= r and (a <= p and b <= q or a <= q and b <= p)])


m10 = {n: top(10, n, 19) for n in range(10, 20)}
print("   m(10, s):", m10, "| m(9, s):", {n: top(9, n, 17) for n in range(9, 18)})
check("m(10, s) = 25, 29, 36, 47, 55, 68 for s = 13..18, and m(9, 15), m(9, 16), m(9; 17, 18) = 34, 42, 55",
      [m10[n] for n in range(13, 19)] == [25, 29, 36, 47, 55, 68] and [top(9, 15, 17), top(9, 16, 17), top(9, 17, 18)] == [34, 42, 55])
BLOCKS["rankten"] = ("\\begin{tabular}{l*{6}{r}}\n$s$ & " + " & ".join(map(str, range(13, 19))) + "\\\\\n\\hline\n$m(10,s)$ & "
                     + " & ".join(str(m10[n]) for n in range(13, 19)) + "\n\\end{tabular}")


def climb(base, one, two, s):
    """The corollary: bound for m(r, s), given m(r-1, .), m(r-1, .), m(r-2, .) and the bound for s - 1. Runs replace the third number where they exist."""
    return max(base(s), one(s - 2) + two(s - 3), 2 * one(s - 3))


direct = {n: max(climb(lambda s: top(9, s, 17), lambda s: top(9, s, 17), lambda s: top(8, s, 15), k) for k in range(4, n + 1)) for n in range(4, 18)}
check("rank 10 without a direct search: graphs in L(10) with a class of at most 17 vertices have |f| <= 60, and 2m(9, 15) = 68",
      max(top(9, 14 + 1, 17) + top(8, 14, 15), 2 * top(9, 14, 17), *(direct[k] for k in range(4, 17))) == 60 and 2 * top(9, 15, 17) == 68)
check("kappa(11): max(89 + 55, 2m(10, 18)) = 144", max(FIB[11] + FIB[10], 2 * m10[18]) == 144 == FIB[12])
ten_s = lambda s: top(10, s, 19)
nine_s = lambda s: top(9, s, 17)
eleven = {s: max(climb(ten_s, ten_s, nine_s, k) for k in range(4, s + 1)) for s in range(4, 20)}
print("   bounds for m(11, s) from the corollary:", eleven)
check("m(11, 19) <= 97 by the corollary; the terms are 89, 55 + 42 = 97 and 2 * 47 = 94",
      eleven[19] == 97 and (ten_s(19), ten_s(17), nine_s(16), ten_s(16)) == (89, 55, 42, 47) and eleven[18] < 97)
check("m(11, 20) <= 116: graphs without adjacent vertices of degree 2 have |f| <= 110; so kappa(12) <= max(144 + 89, 232) = 233",
      2 * ten_s(17) == 110 and max(144 + 89, 2 * 116) == 233 == FIB[13] and ten_s(20) == 89)
check("m(11, 20) >= 110: the hexagon and Gamma_10", (lambda g: rho(g, whole(g), classes(g, whole(g))[0]) == 11 and len(g) == 40 and abs(f_fast(g, whole(g))) == 110)(
    [x for x in KNOWN[3]] + [x << len(KNOWN[3]) for x in KNOWN[10]]))
thirteen19 = max(94, ten_s(19), eleven[18], 2 * ten_s(16))              # 94: the runs for r = 11 with |f| >= 95
low21 = max(144, thirteen19 + ten_s(18), 2 * eleven[18], *(climb(lambda s: 144, lambda s: eleven[s] if s < 19 else thirteen19, ten_s, k) for k in range(7, 21)))
text = read(*LX, "G_runs.txt")
check("m(10, 16) <= 47 also without the direct search: at most 15 vertices give 40, no two adjacent vertices of degree 2 give 44, and program G finds nothing with |f| >= 48",
      direct[15] == 40 and 2 * top(9, 13, 17) == 44 and top(8, 13, 15) <= 21
      and all(re.search(rf"## r10-16-{b}-t48\n(?!.*\n10 )[^#]*bound for f1 21,[^#]*found 0 graphs:\nend 10 16 {b} 48 part 0 of 1\n", text) for b in range(16, 20)))
check("the bound m(10, 16) <= 50 from the corollary is enough for kappa(12)", direct[16] == 50 and max(89, 55 + 42, 2 * 50, 50 + 34, 2 * direct[15]) <= 116)
check("kappa(13): m(11, 19) <= 94, m(12, 21) <= 188 and 2m(11, 19) <= 188, so kappa(13) <= max(233 + 144, 376) = 377",
      thirteen19 == 94 and low21 <= 188 and max(233 + 144, 2 * 188) == 377 == FIB[14])
print("   bounds behind kappa(13): m(11, 18) <=", eleven[18], " m(12, 21) <=", low21)

# the stored lists for rank 10
listE17, listE18 = sound(graphs_C(read(*LE, "W_rank10_17_from50.txt"))), sound(graphs_C(read(*LE, "W_rank10_18_from50.txt")))
listC17, listC18 = sound(graphs_C(read(*LC, "Q2_rank10_17_from50.txt"))), sound(graphs_C(read(*LC, "Q2_rank10_18_from50.txt")))
listC19 = sound(graphs_C(read(*LC, "Q2_rank10_19_19_from50.txt")))
gamma11 = canonical(crossing_graph(*zigzag(11)))
check("rank 9: the list of C has the same 155 graphs with |f| >= 35 as D and E", sound(graphs_C(read(*LC, "Q2_rank9_from35.txt"))) == d9)
check("rank 10, smaller class 17 and 18: C and E have the same 141 and 97 graphs with |f| >= 50",
      set(listC17) == set(listE17) and set(listC18) == set(listE18) and (len(listC17), len(listC18)) == (141, 97))
check("rank 10, smaller class 18: only the hexagon with Gamma_9 has |f| = 68, the next value is 65",
      [g for g, (_, f) in listC18.items() if f == 68] == [canonical(union(KNOWN[3], KNOWN[9]))] and sorted(f for _, f in listC18.values())[-2:] == [65, 68])
check("rank 10, classes 19, 19: 760 graphs with |f| >= 50 in the list of C; largest 89, only Gamma_11 reaches it",
      len(listC19) == 760 and max(f for _, f in listC19.values()) == 89 and [g for g, (_, f) in listC19.items() if f == 89] == [gamma11])


logE19 = read(*LE, "W13_rank10_19.log")
listE19 = sound(graphs_C(read(*LE, "W13_rank10_19_19_from50.txt")))
check("program E, rank 10, 19 chords: every one of 80 parts once; only classes 19, 19, largest |f| 89",
      collections.Counter(re.findall(r"^done R (\d+) N (\d+) part (\d+)/(\d+) ", logE19, re.M)) == collections.Counter(("10", "19", str(p), "80") for p in range(80))
      and {k: v for k, (_, v) in counted(logE19).items()} == {(10, 19, 19): 89})
check("rank 10, classes 19, 19: C and E have the same 760 graphs with |f| >= 50", listE19 == listC19)
SAYS.append((f"both programs find the same ${len(listC19)}$ graphs with $|f|\\ge50$", 1))


def two_adjacent(form):
    """Are there two adjacent vertices with exactly two neighbours each? form: canonical form."""
    degree_of = collections.Counter(v for e in form[1] for v in e)
    return any(degree_of[a] == degree_of[b] == 2 for a, b in form[1])


eleven_graphs = {g for g, (_, f) in listC19.items() if f >= 73}
check("rank 10: 11 graphs with |f| >= 73, all with two adjacent vertices of degree 2; values as in the text",
      len(eleven_graphs) == 11 and all(map(two_adjacent, eleven_graphs))
      and sorted(listC19[g][1] for g in eleven_graphs) == [73, 73, 74, 74, 75, 75, 76, 79, 80, 81, 89])

# the runs of F and G
RUNS = [(10, (17, 17), 59, "g2", 0), (10, (17, 18), 59, "g2", 0), (10, (17, 19), 59, "g2", 0), (10, (18, 18), 73, "g2", 0), (10, (18, 19), 73, "g2", 0),
        (10, (18, 18), 69, "g1", 1), (10, (18, 19), 69, "g1", 1), (10, (19, 19), 73, "g2", 0), (11, (20, 20), 117, "g1", 1), (11, (20, 21), 117, "g1", 1),
        (11, (20, 20), 117, "g2", None), (11, (20, 21), 117, "g2", None), (11, (19, 19), 95, "g2", 1), (11, (19, 20), 95, "g2", 0), (11, (19, 21), 95, "g2", 0),
        (12, (22, 22), 189, "g1", 1), (12, (22, 23), 189, "g1", 1)]


def bound(r, p, q):
    """A proved upper bound for m(r; p, q): exact for r <= 10; for r = 11 the bound 116 of the text."""
    return top(r, p, q) if r <= 10 else 116 if min(p, q) <= 20 else FIB[r + 1]


ok_f = ok_g = True
found = {}
SAYS.append((f"the same ${len(eleven_graphs)}$ graphs with $|f|\\ge73$, namely " + shares(collections.Counter(listC19[g][1] for g in eleven_graphs)), 1))
SAYS.append((f"gives $|f(G_1)|\\ge{117 - top(10, 18, 19)}$ and $|f(G_2)|\\ge{117 - top(9, 17, 18)}$", 1))
SAYS.append((f"\\kappa(13)\\le\\max\\{{{FIB[13]}+{FIB[12]},\\,2\\,m(12,22)\\}}", 1))
SAYS.append((f"\\}}={max(m10[18], m10[16] + top(9, 15, 17), 2 * m10[15])} .", 1))
rows_of = {}
for r, pair, t, way, second in RUNS:                                # one line of the table for each rank, threshold and class sizes
    F_ways, G_ways = rows_of.setdefault((r, t, pair), (set(), set()))
    F_ways.add({"g2": "first", "g1": "second"}[way])
    if second is not None:
        G_ways.add(("first", "second")[second])
table = []
for (r, t, pair), ways in rows_of.items():
    if table and table[-1][0] == (r, t, ways):
        table[-1][1].append(pair)
    else:
        table.append(((r, t, ways), [pair]))
BLOCKS["runs"] = "\n".join(f"{r} & " + "; ".join(f"${a},{b}$" for a, b in pairs) + f" & {t} & " + " & ".join(" and ".join(sorted(w)) for w in ways) + "\\\\"
                           for (r, t, ways), pairs in table)
for r, (a, b), t, way, second in RUNS:
    lines = read(*LX, "W_ext", f"{way}-r{r}-{a}-{b}-t{t}.txt").splitlines()
    head = lines[-1].split()
    ok_f = ok_f and head[:6] == ["end", way, str(r), str(a), str(b), str(t)] and int(head[6]) >= bound(r - 2, a - 3, b - 3) and int(head[7]) >= bound(r - 1, a - 2, b - 2)
    found["F", r, a, b, t, way] = sound(graphs_C("\n".join(lines[:-1])))
    if second is None:
        continue
    name = f"r{r}-{a}-{b}-t{t}" + ("-from-G1" if second else "-from-G2" if r == 11 else "")
    text = read(*LX, "G_runs.txt").split(f"## {name}\n")[1].split("## ")[0].splitlines()
    ends = [x.split() for x in text if x.startswith("end")]
    parts = int(ends[0][-1])
    ok_g = ok_g and sorted(int(x[6]) for x in ends) == list(range(parts)) and all(x[1:5] == [str(r), str(a), str(b), str(t)] and x[-1] == str(parts) for x in ends)
    f1 = {int(x) for x in re.findall(r"bound for f1 (\d+)", "\n".join(text))}
    f2 = {int(x) for x in re.findall(r"bound for f2 (\d+)", "\n".join(text))}
    ok_g = ok_g and len(f1) == 1 and min(f1) >= bound(r - 2, a - 3, b - 3) and (not second or len(f2) == 1 and min(f2) >= bound(r - 1, a - 2, b - 2))
    found["G", r, a, b, t, way] = sound(graphs_C("\n".join(x for x in text if x[0].isdigit())))
# G reads a table for ranks up to r - 2 when it leaves out pairs of neighbourhoods; the bounds for rank r - 1 are tested above
for name, last in ("Q2_largest_by_sizes_to9.txt", 8), ("Q2_bounds_to10.txt", 9), ("Q2_bounds_climb10.txt", 9), ("Q2_bounds_climb12.txt", 10):
    lines = [tuple(map(int, x.split())) for x in read(*LX, name).splitlines()]
    for r in range(2, last + 1):
        table = {}
        for q, a, b, v in lines:
            if q <= r:
                table[a, b] = max(v, table.get((a, b), 1))
        ok_g = ok_g and all(max([1] + [v for (a, b), v in table.items() if a <= p and b <= q or a <= q and b <= p]) >= bound(r, p, q)
                            for p in range(3, 2 * r) for q in range(p, 2 * r))
check("program F: all 17 runs ended, with bounds that are at least the proved ones", ok_f)
check("program G, corrected: all parts of 15 runs ended, with bounds that are at least the proved ones", ok_g and sum(k[0] == "G" for k in found) == 15)
check("F and G find the 11 graphs of the direct search for r = 10, classes 19, 19, |f| >= 73, and no graph in any other run",
      all(set(v) == (eleven_graphs if k[1:4] == (10, 19, 19) else set()) for k, v in found.items()))
subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", "-fopenmp", os.path.join(ROOT, *LX, "W_extend.cpp"), "-o", at("F")], check=True)
subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", os.path.join(ROOT, *LX, "Q2_extend.cpp"), "-o", at("G")], check=True)
stored = lambda *p: os.path.join(ROOT, *p)
open(at("eleven"), "w").write("\n".join(read(*LX, "W_ext", "g2-r10-19-19-t73.txt").splitlines()[:-1]) + "\n")
nine, eight = stored(*LE, "S_gen_rank9_from35.txt"), stored(*LC, "Q_list_rank8_from22.txt")
again = [["g1", "11", "20", "20", "117", "55", "72", nine, eight], ["g1", "11", "20", "21", "117", "55", "72", nine, eight]]
again += [["g2", "11", "19", b, "95", "42", "58", stored(*LE, "W_rank10_17_from50.txt"), nine, eight] for b in ("19", "20", "21")]
again += [["g1", "12", "22", b, "189", "89", "116", at("eleven"), stored(*LE, "W_rank10_18_from50.txt"), nine] for b in ("22", "23")]
os.environ["OMP_NUM_THREADS"] = "1"
out, _ = run_all([[at("F")] + x for x in again])
check("program F, run again for r = 11 and 12 (7 runs): no graph", out.splitlines() == ["end " + " ".join(x[:7]) for x in again])
small = [stored(*LX, "lists", f"M{q}.txt") for q in range(2, 6)]
six = sound(graphs_C(read(*LX, "lists", "M6.txt")))
ok = True
for a, b in ((9, 9), (9, 10), (10, 10)):
    want = {g for g, (z, f) in six.items() if z == (a, b) and f >= 8 and two_adjacent(g)}
    x, _ = run_all([[at("F"), "g2", "6", str(a), str(b), "8", str(top(4, a - 3, b - 3)), str(top(5, a - 2, b - 2))] + small])
    y, _ = run_all([[at("G"), "6", str(a), str(b), "8", stored(*LX, "Q2_largest_by_sizes_to9.txt")] + small])
    clean = lambda text: set(sound(((r, *sorted((m, n)), f), adj) for (r, m, n, f), adj in graphs_C("\n".join(q for q in text.splitlines() if q[0].isdigit()))))
    print(f"   rank 6, classes {a}, {b}, |f| >= 8: {len(want)} graphs in the list, F finds {len(clean(x))}, G finds {len(clean(y))}")
    ok = ok and clean(x) == clean(y) == want
check("F and G against the complete list for rank 6, classes 9, 9 to 10, 10, |f| >= 8", ok)
open(at("one"), "w").write("6 8 10 4 20 72 36 136 5 10 17 66 33 130\n")
_, log = run_all([[at("G"), "7", "11", "11", "10", stored(*LX, "Q2_largest_by_sizes_to9.txt"), at("one")]])
check("program G uses the graph with two components and classes 8, 10 or 9, 9 (the error that was corrected)", "1 graphs in the lists, 1 cores with classes" in log)
NUMBERS += [141, 97, 377]
BLOCKS["refined"] = "\n".join(
    ["$r$ & $\\kappa(r-1)+\\kappa(r-2)$ & $m(r-1,2r-4)$ & twice & $\\kappa(r)\\le$ & source\\\\\n\\hline"]
    + [f"{r} & ${FIB[r]}+{FIB[r - 1]}={FIB[r + 1]}$ & $m({r - 1},{2 * r - 4})" + (f"={LIMIT[r]}" if r > 5 else f"={SMALL[2 * r - 4]}")
       + f"$ & {2 * (LIMIT[r] if r > 5 else SMALL[2 * r - 4])} & {FIB[r + 1]} & " + (SOURCES[r] if r > 5 else "Lemma~\\ref{lem:seven}") + "\\\\" for r in range(3, 11)])
H11 = ("code", "homology-rank-11")
eleven_table = {tuple(map(int, w[:2])): tuple(map(int, w[2:])) for w in (x.split() for x in read(*H11, "results", "package-run", "merge.txt").splitlines())
                if len(w) == 5 and all(y.isdigit() for y in w)}         # class sizes: number of graphs found, largest |f|, largest b
m11 = max(eleven[19], ten_s(20), *(v[1] for v in eleven_table.values()))
check("m(11, 20) = 110 = 2 * F_10 from the lists for rank 11 with a smaller class of 20 vertices; smaller classes give at most 97",
      set(eleven_table) == {(20, 20), (20, 21)} and max(v[1] for v in eleven_table.values()) == 110 == m11 == 2 * FIB[10] and 2 * m11 <= 233)
SAYS += [(f"show directly that $m(11,20)={m11}$: the largest $|f|$ in them is ${m11}$, and $m(11,19)\\le{eleven[19]}$. This confirms $\\kappa(12)={FIB[13]}$", 1),
         (f"uses only that $m(11,20)\\le{FIB[13] // 2}$; the value ${m11}$ comes from lists", 1)]
BLOCKS["refined"] += "\n" + "\n".join(["11 & $89+55=144$ & $m(10,18)=" + str(m10[18]) + "$ & " + str(2 * m10[18]) + " & 144 & C, E\\\\",
                                      "12 & $144+89=233$ & $m(11,20)=" + str(m11) + "$ & " + str(2 * m11) + " & 233 & C, E\\\\"])

# program W: direct searches for r = 9 to 12, and the second argument for kappa(r) <= F_(r+1), r <= 13
LW = ("code", "kappa-direct")
stored_w, parts_w, seconds_w, piece = {}, collections.defaultdict(list), collections.Counter(), []
for w in map(str.split, read(*LW, "results", "parts-summary.txt").splitlines()):
    if w[0] == "sizes":
        piece.append((tuple(map(int, w[1:4])), int(w[4]), int(w[5])))
    elif w[0] == "done":
        parts_w[int(w[1]), int(w[2])].append((*map(int, w[4].split("/")), int(w[6]), int(w[8])))
        for sizes, number, big in piece:
            a = stored_w.get(sizes, (0, 0))
            stored_w[sizes] = a[0] + number, max(a[1], big)
        good_piece = all(sizes[:2] == (int(w[1]), int(w[2])) for sizes, _, _ in piece)
        check("program W: a part has sizes of another case", False) if not good_piece else None
        piece = []
    elif w[0] == "seconds":
        seconds_w["all"] += float(w[1])
check(f"program W, stored results: {sum(map(len, parts_w.values()))} parts, each once, and their trees add up to all trees; {seconds_w['all'] / 3600:.1f} core-hours",
      set(parts_w) == {(10, n) for n in range(10, 20)} | {(11, 19), (11, 20), (11, 21), (12, 22), (12, 23)} and all(
          sorted(t[0] for t in l) == list(range(l[0][1])) and len({(t[1], t[3]) for t in l}) == 1 and sum(t[2] for t in l) == l[0][3] for l in parts_w.values()))
all_w = {tuple(map(int, w[1:4])): (int(w[4]), int(w[5])) for w in map(str.split, read(*LW, "results", "all_sizes.txt").splitlines())}
check("program W: the table of all sizes holds these sums", {k: v for k, v in all_w.items() if k[0] >= 10} == stored_w)
of_e = collections.defaultdict(lambda: (0, 0))
for log in (logE8, logE9, read(*LE, "W_rank10_10to18.log"), read(*LE, "W13_rank10_19.log")):
    for w in map(str.split, log.splitlines()):
        if w[:1] == ["sizes"]:
            k = tuple(map(int, w[1:4]))
            of_e[k] = of_e[k][0] + int(w[4]), max(of_e[k][1], int(w[6]))
of_e.update({(11, *k): v[:2] for k, v in eleven_table.items()})
same = [k for k in all_w if k in of_e]
check("programs W and E: the same numbers of sets and the same largest |f| for all 32, 41 and 51 pairs of class sizes for r = 8, 9, 10, and for both pairs for r = 11 with 20 vertices",
      collections.Counter(k[0] for k in same) == {8: 32, 9: 41, 10: 51, 11: 2} and len(same) == len(of_e) and all(all_w[k] == of_e[k] for k in same))
subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", os.path.join(ROOT, *LW, "W_direct.cpp"), "-o", at("W")], check=True)
again_w = {}
for r, n in [(r, n) for r in range(2, 9) for n in range(r, 2 * r)] + [(9, 16), (9, 17), (10, 19), (11, 21)]:
    out = subprocess.run([at("W"), str(r), str(n), "1000", "0", "1"], check=True, capture_output=True, text=True).stdout.splitlines()
    done_w = re.fullmatch(r"done \d+ \d+ part 0/1 trees (\d+) of (\d+) .*", out[-1])
    check(f"program W, r = {r}, {n}: the run ended", bool(done_w) and done_w[1] == done_w[2]) if not (done_w and done_w[1] == done_w[2]) else None
    again_w.update({tuple(map(int, x.split()[1:4])): tuple(map(int, x.split()[4:])) for x in out if x.startswith("sizes")})
check("program W, run again for r = 2..8 with all sizes, and for r = 9 (16, 17), r = 10 (19) and r = 11 (21): the stored numbers",
      again_w == {k: v for k, v in all_w.items() if k[0] <= 8 or k[:2] in {(9, 16), (9, 17), (10, 19), (11, 21)}})
largest_w = collections.Counter()
for k, v in all_w.items():
    largest_w[k[:2]] = max(largest_w[k[:2]], v[1])
KW, MW = {0: 1, 1: 1}, {}


def m_w(r, s):
    """The bound for m(r, s) from the lists of W and the corollary on class sizes."""
    return 1 if r <= 1 or s <= 2 else KW[r] if s >= 2 * r - 1 else MW[r, s]


for r in range(2, 14):
    KW[r] = max(KW[r - 1] + KW[r - 2], 2 * m_w(r - 1, 2 * r - 4))
    for s in range(3, 2 * r - 1):
        new = 0 if s < r else largest_w[r, s] if (r, s) in largest_w else max(m_w(r - 1, s - 2) + m_w(r - 2, s - 3), 2 * m_w(r - 1, s - 3))
        MW[r, s] = max(m_w(r - 1, s), m_w(r, s - 1), new)
check("second argument, from the lists of W alone: kappa(r) <= F_(r+1) for r = 2..13, with m(11, 19) <= 89, m(12, 21) <= 162 and m(12, 22) <= 178",
      all(KW[r] == FIB[r + 1] for r in range(2, 14)) and (MW[11, 19], MW[12, 21], MW[12, 22]) == (89, 162, 178) and low21 == 162)
script_w = subprocess.run([sys.executable, "-I", os.path.join(ROOT, *LW, "W_chain13.py"), "all", os.path.join(ROOT, *LW, "results", "all_sizes.txt")], capture_output=True, text=True)
check("the referee's script for these bounds gives its stored output", script_w.returncode == 0 and script_w.stdout.strip() == read(*LW, "results", "chain_all.txt").strip())
w178 = list(map(int, read(*LW, "results", "L12_22").split()))
rows178 = w178[4:]
adj178 = [sum(1 << (22 + j) for j, x in enumerate(rows178) if x >> i & 1) for i in range(22)] + rows178
sides178 = rows178, [sum(1 << j for j, x in enumerate(rows178) if x >> i & 1) for i in range(22)]
check("the stored graph for r = 12 with |f| = 178, computed again: 22 + 22 vertices, reduced, every vertex with two neighbours, rank 12",
      w178[:4] == [12, 22, 22, 178] and len(rows178) == 22 and rank2(rows178) == 12 and abs(f_fast(adj178, (1 << 44) - 1)) == 178 == 2 * FIB[11]
      and all(x.bit_count() > 1 and not any(i != j and not x & ~y for j, y in enumerate(side)) for side in sides178 for i, x in enumerate(side)))
stored_lists = {"cmp_L8": 64, "cmp_L10_17": 141, "cmp_L10_18": 97, "cmp_L10_19": 760}
check("stored comparisons of the graphs of W with the lists of C and E for large |f|: no difference",
      all(f"ours {n} graphs" in read(*LW, "results", f) and f"stored {n} graphs" in read(*LW, "results", f) and "only ours 0, only stored 0" in read(*LW, "results", f)
          for f, n in stored_lists.items()) and "stored 155 graphs" in read(*LW, "results", "cmp_L9") and "only stored 0" in read(*LW, "results", "cmp_L9")
      and sum(int(x.split()[3]) >= 35 for x in read(*LW, "results", "L9").splitlines()) == 155)
runs_w = {f: read(*LW, "results", f"F_{f}.log") for f in ("g2_11_19_19", "g2_11_19_20", "g2_11_19_21", "g1_12_22_22", "g1_12_22_23")}
check("program F on the graphs of W, thresholds 95 and 189: no graph", all("found 0 graphs" in v and f" t={95 if f[3:5] == '11' else 189}:" in v for f, v in runs_w.items()))
SAYS += [(f"For $r=11$ the largest $|f|$ is ${largest_w[11, 19]}$, ${largest_w[11, 20]}$, ${largest_w[11, 21]}$ for $n=19,20,21$, "
          f"and for $r=12$ it is ${largest_w[12, 22]}$ and ${largest_w[12, 23]}$ for $n=22$ and $n=23$.", 1),
         (f"So $m(11,19)={MW[11, 19]}$ and, since $m(12,21)\\le{MW[12, 21]}$, also $m(12,22)={MW[12, 22]}$. "
          f"Hence $\\kappa(13)\\le\\max\\{{{FIB[13]}+{FIB[12]},\\,2\\cdot{MW[12, 22]}\\}}={KW[13]}$.", 1),
         (f"it follows that $m(11,19)\\le{thirteen19}$", 1), (f"for $r=12$ gives $m(12,21)\\le{low21}$", 1),
         (f"it follows that $m(12,22)\\le{2 * thirteen19}$. So $\\kappa(13)\\le\\max\\{{{FIB[14]},{4 * thirteen19}\\}}={FIB[14]}$.", 1),
         (f"uses only that $m(12,22)\\le{FIB[14] // 2}$; the value ${MW[12, 22]}$ comes from a further program, W, alone", 1),
         (f"$\\kappa(11)={FIB[12]}$, $\\kappa(12)={FIB[13]}$ and $\\kappa(13)={FIB[14]}$.", 1),
         (f"The values $m(10,15)={m10[15]}$ and $m(10,16)={m10[16]}$ come from", 1),
         ("$\\kappa(g)=F_{g+1}$ for $g\\le13$ (by computer for $g\\ge6$)", 1)]
BLOCKS["refined"] += f"\n13 & ${FIB[13]}+{FIB[12]}={FIB[14]}$ & $m(12,22)={MW[12, 22]}$ & {2 * MW[12, 22]} & {FIB[14]} & W\\\\"
better_is_smaller = [g for g in range(13, 40) if Fraction(1677, 2104) * Fraction(1677, 1000) ** g < 377 * 2 ** (g - 13)]
check("377 * 2^(g-13) is the better bound for 13 <= g <= 16, and the bound with 1.677 from g = 17 on", better_is_smaller == list(range(17, 40)))
SAYS.append((f"which is the better bound for $g\\le{better_is_smaller[0] - 1}$. From $g={better_is_smaller[0]}$ on", 1))

# ------------------------------------------------ 7b. extreme Khovanov homology, all pictures, Turaev genus of the sums

print("--- 7b. Homology of the independence complexes")
HOM = ("code", "homology")
subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", os.path.join(ROOT, *HOM, "D11_homology.cpp"), "-o", at("homology")], check=True)


def betti(graphs):
    """[{degree: rank}] for bipartite graphs (class size m, rows over the other class), over the integers and modulo 2 and 3.
    Every pivot over the integers must be +-1; then the homology is free and the ranks are the same over every field."""
    lines = "".join(f"0 {m} {len(rows)} 0 {' '.join(map(str, rows))}\n" for m, rows in graphs)
    q = subprocess.run(["nice", "-n", "19", at("homology"), "0", "2", "3"], input=lines, capture_output=True, text=True, check=True)
    out = []
    for line in q.stdout.splitlines():
        hit = re.match(r"\d+ \d+ \d+ f=\d+ b=(\d+) H=(\S*) Z=unit ", line)
        h = {int(a): int(b) for a, b in (x.split(":") for x in hit.group(2).split(",") if x)}
        assert sum(h.values()) == int(hit.group(1))
        out.append(h)
    assert len(out) == len(graphs) and q.stderr.strip().endswith(" 0 with a pivot other than +-1, 0 where the moduli differ")
    return out


def as_rows(adj, live=None):
    """An induced subgraph of a bipartite graph in the form that betti() reads."""
    live = whole(adj) if live is None else live
    X, Y = classes(adj, live)
    place = {v: i for i, v in enumerate(members(Y))}
    return len(place), [sum(1 << place[w] for w in members(adj[x] & live)) for x in members(X)]


total = lambda h: sum(h.values())
signed = lambda h: abs(sum(k * (-1) ** d for d, k in h.items()))
LISTS = {}
for r in range(2, 7):
    text_C = run_all([[at("C"), str(r), str(2 * r - 1), str(i), "3"] for i in range(3)])[0]
    LISTS[r] = list({canonical(adj): (x, adj) for x, adj in graphs_C(text_C)}.values())
BETTI = {r: betti([as_rows(adj) for _, adj in LISTS[r]]) for r in LISTS}
more = {r: sum(total(h) > x[3] for (x, _), h in zip(LISTS[r], BETTI[r])) for r in LISTS}
print("   graphs with b > |f| for r = 2..6:", more)
check("r = 2..6, integer matrix reduction: homology free for all 1, 3, 15, 145, 2145 graphs, Euler characteristic +-f, largest b = F_(r+1)",
      [len(LISTS[r]) for r in LISTS] == [1, 3, 15, 145, 2145]
      and all(signed(h) == x[3] for r in LISTS for (x, _), h in zip(LISTS[r], BETTI[r])) and all(max(map(total, BETTI[r])) == FIB[r + 1] for r in LISTS))
check("largest b with a class of at most 2r-2 vertices: 4, 6, 10 for r = 4, 5, 6",
      [max(total(h) for (x, _), h in zip(LISTS[r], BETTI[r]) if x[1] <= 2 * r - 2) for r in (4, 5, 6)] == [4, 6, 10])


def graph_of(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


cycle = lambda places: [(places[i - 1], places[i]) for i in range(len(places))]
pair = graph_of(11, cycle(range(6)) + cycle([0, 6, 7, 8, 9, 10]))
only = [canonical(adj) for (x, adj), h in zip(LISTS[4], BETTI[4]) if total(h) > x[3]]
check("b = |f| for r = 2, 3; the only graph of L(4) with b > |f| is two hexagons with a common vertex, with ranks 1, 1 in degrees 2, 3",
      more[2] == more[3] == 0 and only == [canonical(pair)] and betti([as_rows(pair)]) == [{2: 1, 3: 1}])
check("the independence complex of Gamma_m, m = 2..8, has homology of rank F_m in degree m-2 only",
      betti([as_rows(KNOWN[m]) for m in range(2, 9)]) == [{m - 2: FIB[m]} for m in range(2, 9)])
ok, equal = True, {}
for r in range(2, 6):
    jobs = [(adj, live) for _, adj in LISTS[r] for v in range(len(adj))
            for live in (whole(adj), whole(adj) & ~(1 << v), whole(adj) & ~(1 << v) & ~adj[v])]
    values = [total(h) for h in betti([as_rows(*x) for x in jobs])]
    triples = [values[i:i + 3] for i in range(0, len(values), 3)]
    ok = ok and all(a <= b + c for a, b, c in triples)
    equal[r] = max(map(sum, triples))
check("r = 2..5, every vertex v: b(G) <= b(G-v) + b(G-N[v]); the largest b(G) + b(G-v) + b(G-N[v]) is 2F_(r+1)",
      ok and equal == {r: 2 * FIB[r + 1] for r in range(2, 6)})
ok = True
for first in (1, 2):                                                # chains of hexagons; the intervals have length 1 and 2 in turn
    for r in range(1, 5):
        edges, n, last = [], 0, None
        for i in range(r):
            if last is not None:
                if (first + i) % 2:
                    edges.append((last, n))
                    last, n = n, n + 1
                edges.append((last, n))
            edges += cycle(range(n, n + 6))
            last, n = n + 1, n + 6
        adj = graph_of(n, edges)
        ok = ok and betti([as_rows(adj)]) == [{2 * r - 1: FIB[r + 2]}] and (r == 1 or rho(adj, whole(adj), classes(adj, whole(adj))[0]) >= r + 2)
check("chains of r = 1..4 hexagons: F_(r+2) in degree 2r-1 only, and rank at least r+2 for r >= 2", ok)
split_b = lambda k, c, t, K, C, T: (k + t) * C + c * (K + T) + t * T + k * K
check("the numbers (1, 2, 1) for both sides give 10 > F_6 = 8", split_b(1, 2, 1, 1, 2, 1) == 10 and FIB[6] == 8)
stored = [(tuple(map(int, line.split()[1:4])), line) for line in read(*HOM, "D11_full_ranks2to7_and_8.txt").splitlines() if line.startswith("sizes")]   # two parts for r = 8
field = lambda line, name: int(re.search(re.escape(name) + r" (\d+)", line).group(1))
check("stored output for r = 2..8: nothing uncertified, no torsion, largest b = F_(r+1); 16 and 26 if a class has at most 12 and 14 vertices (r = 7, 8)",
      all(field(x, "torsion_not_excluded") == field(x, "wedge_not_shown") == 0 for _, x in stored)
      and all(max(field(x, "largest_b") for k, x in stored if k[0] == r) == FIB[r + 1] for r in range(2, 9))
      and [max(field(x, "largest_b") for k, x in stored if k[0] == r and k[1] <= 2 * r - 2) for r in (7, 8)] == [16, 26])
hits = sum(field(x, "graphs") for k, x in stored if k[0] == 8)
sample = int(re.search(r"\] (\d+) \1 common \1 different 0", read(*HOM, "compare_7and8.txt").splitlines()[1]).group(1))
check("stored comparison for r = 7: 43,032 graphs, no difference", " 43032 43032 common 43032 different 0 " in read(*HOM, "compare_7and8.txt"))
NUMBERS += [hits, sample]


def picture(points, tree, others):
    """Rows of the graph of a tree and further edges: which tree edges lie on the path between the ends of each further edge."""
    side = []                                                       # for each tree edge the points on one side of it
    for e in tree:
        part, grown = {e[0]}, True
        while grown:
            grown = False
            for g in tree:
                if g != e and (g[0] in part) != (g[1] in part):
                    part |= set(g)
                    grown = True
        side.append(part)
    return [sum(1 << i for i, s in enumerate(side) if (a in s) != (b in s)) for a, b in others]


full = lambda m, rows: [sum(1 << (m + j) for j, x in enumerate(rows) if x >> i & 1) for i in range(m)] + rows
theta = 1.6
for _ in range(60):
    theta -= (theta ** 3 - theta ** 2 - 2) / (3 * theta ** 2 - 2 * theta)
gamma = 1 - math.log2(theta)
eta, ok, above = 1 - 3 * gamma, True, 0
for _ in range(20000):                                              # random trees and graphs, planar or not; most edges join leaves
    n = random.randint(5, 9)
    tree = [(random.randrange(i), i) for i in range(1, n)]
    ends = [v for v in range(n) if sum(v in e for e in tree) == 1 or random.random() < .1]
    others = [e for e in itertools.combinations(ends, 2) if random.random() < .9]
    rows = picture(n, tree, others)
    value, rank = abs(f_fast(full(n - 1, rows), whole(full(n - 1, rows)))), rank2(rows)
    ok = ok and value <= 2 ** (eta * rank + gamma * len(rows)) + 1e-9 and value <= 2 ** max(rank - 1, 0)
    above += value > FIB[rank + 1]
check(f"20,000 random trees with a graph: |f| <= 2^(eta rho + gamma |X|) and |f| <= 2^(rho-1); {above} of them exceed F_(rho+1)", ok and above > 0)
ok = True
for r in range(2, 8):
    for _ in range(5):                                              # a random tree with r+1 leaves and three edges at every other point
        tree, leaves, n = [(0, 1), (0, 2), (0, 3)], [1, 2, 3], 4
        while len(leaves) < r + 1:
            p = leaves.pop(random.randrange(len(leaves)))
            tree += [(p, n), (p, n + 1)]
            leaves += [n, n + 1]
            n += 2
        rows = picture(n, tree, list(itertools.combinations(leaves, 2)))
        adj = full(len(tree), rows)
        ok = ok and rank2(rows) == r and abs(f_fast(adj, whole(adj))) == 2 ** (r - 1)
check("complete graph on the r+1 leaves of a cubic tree, r = 2..7: rank r and |f| = 2^(r-1)", ok)

# ------------------------------------------------ 7c. the bound with 1.677 and the exception in the remark on the golden ratio

print("--- 7c. The bound with the constant 1.677")
XI, ZETA_Y = Fraction(2000, 1677), Fraction(263, 250)
LAMBDA = Fraction(1677, 1000) / (XI * ZETA_Y) ** 2
CASES = [("S1", [(1, 3, 2), (1, 3, 2)]), ("S2", [(1, 3, 1), (2, 4, 3)]), ("I1", [(2, 4, 3), (1, 2, 2)]), ("I2", [(2, 3, 3), (2, 3, 3)]),
         ("I3", [(2, 3, 5), (1, 2, 2)]), ("I4.0", [(2, 3, 4), (2, 3, 4)]), ("I4.b", [(2, 3, 4), (4, 6, 5), (3, 4, 4)]),
         ("I4.c", [(2, 3, 4), (3, 5, 3), (3, 5, 4)]), ("T.a2", [(3, 5, 5), (4, 5, 5), (3, 4, 4)]), ("T.a3", [(2, 3, 4), (4, 5, 6), (3, 4, 4)]),
         ("N.a1", [(2, 4, 5), (4, 5, 5)]), ("N.a2", [(2, 3, 5), (4, 5, 5), (4, 5, 5)]), ("N.c", [(2, 3, 5), (3, 5, 5), (3, 5, 3)])]
factor = lambda i, j, k: 1 / (LAMBDA ** i * XI ** j * ZETA_Y ** k)
sums = {name: sum(factor(*loss) for loss in losses) for name, losses in CASES}
check("lambda = 4716275733/4426816000, and lambda, xi, zeta >= 1", LAMBDA == Fraction(4716275733, 4426816000) and min(LAMBDA, XI, ZETA_Y) >= 1)
check("the 13 inequalities hold with exact fractions, and (S1) is an equality", len(sums) == 13 and max(sums.values()) == sums["S1"] == 1)
check("lambda xi^2 zeta^2 = 1.677 and 1/(xi zeta) = 1677/2104 < 0.798",
      LAMBDA * XI ** 2 * ZETA_Y ** 2 == Fraction(1677, 1000) and 1 / (XI * ZETA_Y) == Fraction(1677, 2104) < Fraction(798, 1000))
fraction = lambda x: f"\\frac{{{x.numerator}}}{{{x.denominator}}}"
SAYS += [(f"Let $\\xi={fraction(XI)}$, $\\zeta={fraction(ZETA_Y)}$ and $\\lambda=\\frac{{1677}}{{1000\\,\\xi^2\\zeta^2}}={fraction(LAMBDA)}={str(float(LAMBDA))[:6]}\\ldots$", 1),
         (f"\\kappa(r)\\le\\tfrac{{1677}}{{2104}}\\,(1.677)^r<0.798\\cdot1.677^{{\\,r}}", 1), ("F_{g+1}\\le\\kappa(g)\\le0.798\\cdot1.677^{\\,g}", 1),
         ("\\kappa(g)\\le\\frac{1677}{2104}\\,(1.677)^g", 2),
         (f"$\\lambda={str(float(LAMBDA))[:6]}\\ldots$, $\\xi={str(float(XI))[:6]}\\ldots$ and $\\zeta={float(ZETA_Y)}$", 1)]
new_bound = lambda r: Fraction(1677, 2104) * Fraction(1677, 1000) ** r
check("the bound is above F_(r+1) and below theta^(r+1)/2 for r = 1..40",
      all(FIB[r + 1] < new_bound(r) < theta ** (r + 1) / 2 for r in range(1, 41)))
check("it is below 233 * 2^(r-12) for r = 15..40 and above it for r = 13 and 14",
      all((new_bound(r) < 233 * 2 ** (r - 12)) == (r >= 15) for r in range(13, 41)))


def rounded(x):
    """A fraction in (0, 1], rounded to six places."""
    n = round(x * 10 ** 6)
    return f"{n // 10 ** 6}.{n % 10 ** 6:06d}"


BLOCKS["cases"] = "\n".join(["case & losses of the terms & sum\\\\", "\\hline"] + [
    f"({name}) & " + ", ".join(f"$({i};{j};{k})$" for i, j, k in losses) + f" & ${rounded(sums[name])}$\\\\" for name, losses in CASES])
low, high = 1.0, 2.0
for _ in range(80):                                                 # the largest tau with 4 tau^(9/2) + tau <= 1
    middle = (low + high) / 2
    low, high = (low, middle) if 4 * middle ** -4.5 + 1 / middle <= 1 else (middle, high)
SAYS += [(f"Then $\\tau^{{-1}}\\ge{high:.6f}$.", 1), (f"whether the number ${high:.6f}$ can be reached", 1)]
xi = 2 / high
weights = 1.0, xi, high ** .5 / xi
largest_sums = {name: sum(weights[0] ** -i * weights[1] ** -j * weights[2] ** -k for i, j, k in losses) for name, losses in CASES}
too_large = [name for name, value in largest_sums.items() if value > 1 + 1e-9]
check("at the weights of the limit the sums above 1 are those of I4.b, I4.c, T.a3 and N.c", too_large == ["I4.b", "I4.c", "T.a3", "N.c"])


def rate(log_xi, log_zeta):
    """The smallest lambda xi^2 zeta^2 for which all 13 sums are at most 1, for these xi and zeta."""
    x, z = math.exp(log_xi), math.exp(log_zeta)
    low, high = x * x * z * z, 4.0                                  # lambda >= 1
    for _ in range(40):
        middle = (low + high) / 2
        a = middle / (x * x * z * z)
        good = all(sum(a ** -i * x ** -j * z ** -k for i, j, k in losses) <= 1 for _, losses in CASES)
        low, high = (low, middle) if good else (middle, high)
    return high


def smallest(f, low, high):
    """The least value of a function which first falls and then rises. Here log(rate) is convex, because the sums are convex in the logarithms."""
    for _ in range(45):
        a, b = low + (high - low) * .382, low + (high - low) * .618
        low, high = (low, b) if f(a) < f(b) else (a, high)
    return f((low + high) / 2)


best_rate = smallest(lambda u: smallest(lambda v: rate(u, v), 0, .3), 0, .4)
print("   smallest rate for the 13 inequalities:", round(best_rate, 5))
SAYS.append((f"can be satisfied is about ${best_rate:.4f}$", 1))
ok, count, largest, above = True, 0, 0, 0
for _ in range(20000):                                              # random pictures, planar or not
    n = random.randint(4, 9)
    tree = [(random.randrange(i), i) for i in range(1, n)]
    ends = [v for v in range(n) if sum(v in e for e in tree) == 1 or random.random() < .2]
    rows = picture(n, tree, [e for e in itertools.combinations(ends, 2) if random.random() < .8])
    adj = full(n - 1, rows)
    value, rank = abs(f_fast(adj, whole(adj))), rank2(rows)
    weight = LAMBDA ** rank * XI ** len(rows) * ZETA_Y ** (n - 1)
    ok, count = ok and value <= weight, count + (value > 0)
    largest, above = max(largest, value / weight), above + (value > FIB[rank + 1])
hexagon = 2 / (LAMBDA ** 2 * XI ** 3 * ZETA_Y ** 3)
check(f"20,000 random pictures: |f| <= Phi; f is not 0 for {count} of them, {above} exceed F_(rho+1)", ok and count > 2000 and above > 0)
print("   largest |f|/Phi:", round(float(largest), 6), "| hexagon:", round(float(hexagon), 6))
check("the hexagon gives |f|/Phi = 0.8922..., and no random picture gives more", largest <= hexagon and str(float(hexagon)).startswith("0.8922"))
totals = read("code", "exponential-bound", "results", "D14_total.out")
check("stored totals of the second test program: 12,469,919 pictures", "12469919" in totals.replace(",", ""))
NUMBERS += [12469919]

print("   the exception in the remark on the golden ratio")
tree = [(i, i + 1) for i in range(8)] + [(i, 16 - i) for i in range(1, 8)]
ring_of_leaves = [0] + list(range(8, 16))
others = list(zip(ring_of_leaves, ring_of_leaves[1:] + [0])) + [(12, v) for v in (0, 8, 9, 10, 14, 15)]
rows = picture(16, tree, others)
adj = full(15, rows)
X = classes(adj, whole(adj))[0]
stored_rows = list(map(int, read("code", "golden-ratio", "D19_counterexample_rank8_rows.txt").split()))
check("it is the stored graph, and it is a circle graph (Naji's equations)", canonical(adj) == canonical(full(15, stored_rows)) and naji(adj))
two = [v for v in range(30) if bin(adj[v]).count("1") == 2]
check("15 + 15 vertices, reduced, rho = 8, |f| = 17, four vertices with two neighbours, no two of them adjacent",
      len(rows) == 15 and make_reduced(adj) == whole(adj) and rank2(rows) == 8 and abs(f_fast(adj, whole(adj))) == 17
      and len(two) == 4 and not any(adj[a] >> b & 1 for a in two for b in two))


def rank_after_reduction(live, adj=adj):
    """rho of the reduced graph without its components that are single edges."""
    place = {v: i for i, v in enumerate(members(live))}
    small = [sum(1 << place[w] for w in members(adj[v] & live)) for v in place]
    left = make_reduced(small)
    left = sum(p for p in parts_of(small, left) if bin(p).count("1") != 2)
    return rho(small, left, classes(small, left)[0])


ok = True
for v in two:
    for p, q in itertools.permutations(members(adj[v])):
        terms = [whole(adj) & ~(adj[q] | 1 << q), whole(adj) & ~(1 << q) & ~(adj[p] | 1 << p)]
        ok = ok and sorted(abs(f_fast(adj, s)) for s in terms) == [5, 12]
        ok = ok and [rho(adj, s, X) for s in terms] == [7, 7] == [rank_after_reduction(s) for s in terms]
check("all eight pairs of terms: |f| = 5 and 12, and rank 7 before and after the reduction", ok)
steps = [sum(map(int, re.findall(r" no_step (\d+) ", read("code", "golden-ratio", "results", f"rank{r}_complete.out")))) for r in (7, 8)]
check("stored runs of the second program: no exception for rank 7, one for rank 8", steps == [0, 1])
check("stored counts of the first program: 107,320 planar pictures with 4 to 8 points", "planar pictures: 107320;" in read("code", "golden-ratio", "results", "D16_summary.out"))
NUMBERS += [107320]
check("F_(r+1) <= phi^r for r = 1..12", all(FIB[r + 1] <= ((1 + 5 ** .5) / 2) ** r for r in range(1, 13)))


print("   the fans")


def step(small):
    """'P' or 'R' if the condition of this name in the remark holds, otherwise None."""
    two = [v for v, x in enumerate(small) if bin(x).count("1") == 2]
    if any(small[v] >> w & 1 for v in two for w in two):
        return "P"
    side = classes(small, whole(small))[0]
    rank = rho(small, whole(small), side)
    for v in two:
        for p, q in itertools.permutations(members(small[v])):
            for live in whole(small) & ~(small[q] | 1 << q), whole(small) & ~(1 << q) & ~(small[p] | 1 << p):
                if f_fast(small, live) == 0 or rank_after_reduction(live, small) <= rank - 2:
                    return "R"
    return None


chi = lambda k: (0, 1, -1)[k % 3]
ok_f, ok_step, count = True, True, 0
for n in range(4, 17):                                              # leaves 0..n, inner points n+1..2n-1; the inner point n+i carries leaf i
    tree = [(n + i, n + i + 1) for i in range(1, n - 1)] + [(i, n + i) for i in range(1, n)] + [(0, n + 1), (n, 2 * n - 1)]
    for a in range(1, n):
        others = [(i, (i + 1) % (n + 1)) for i in range(n + 1)] + [(a, k) for k in range(n + 1) if abs(a - k) not in (0, 1, n)]
        rows = picture(2 * n, tree, others)
        small = full(len(tree), rows)
        ok_f = ok_f and rank2(rows) == n and f_fast(small, whole(small)) == (-1) ** n * a * (n - a) + chi(a) * chi(n - a)
        ok_step = ok_step and make_reduced(small) == whole(small) and (step(small) is None) == (min(a, n - a) >= 4)
        count += 1
        if (n, a) == (8, 4):
            check("the exception for rank 8 is the fan with a = b = 4", canonical(small) == canonical(adj))
check(f"{count} fans with a + b = 4..16: rank a + b and the formula for f, with its sign", ok_f)
check("neither (P) nor (R) holds exactly when a, b >= 4", ok_step)
known = read("code", "known-bounds", "decycling.txt")
hit = re.search(r"\(6, -4\): (\d+), .*\(6, 1\): (\d+)\}", known)
SAYS.append((f"there are ${hit[2]}$ with $\\operatorname{{dec}}=\\rho$", 1))
SAYS.append((f"and ${hit[1]}$ with $\\operatorname{{dec}}=\\rho-5$", 1))

# ------------------------------------------------ 7d. homology for ranks 9 and 10, from the stored tables

print("--- 7d. Homology for ranks 9 and 10 (stored tables)")
H9 = ("code", "homology-ranks-9-10")


def merged(folder, rank, sizes):
    """The stored output of merge.py, after merge.py has been run again on the outputs of all parts; the table by class sizes."""
    files = sorted(glob.glob(os.path.join(ROOT, *H9, folder, "betti9-p*.txt")))
    old = read(*H9, folder, "merge.txt")
    parts = re.search(r"(\d+) of \1 parts are present", old).group(1)
    q = subprocess.run([sys.executable, "-I", os.path.join(ROOT, *H9, "merge.py"), str(rank), sizes, parts, *files], capture_output=True, text=True)
    check(f"{folder}: the {parts} parts, added up again, give the stored table, which is complete",
          q.returncode == 0 and q.stdout.strip() == old.strip() and old.strip().splitlines()[-1].startswith("COMPLETE"))
    table = {tuple(map(int, w[:2])): list(map(int, w[2:])) for w in (x.split() for x in old.splitlines()) if len(w) == 13 and all(y.isdigit() for y in w)}
    return old, table


nine_text, nine_table = merged("rank9", 9, "all")
ten_text, ten_table = merged("rank10-size18", 10, "18")
check("rank 9, smaller class 16: largest b 42; all 41 pairs of class sizes: largest b 55, all homology groups with a finished computation free",
      max(v[2] for k, v in nine_table.items() if k[0] == 16) == 42 and len(nine_table) == 41 and max(v[2] for v in nine_table.values()) == 55)
check("rank 10, smaller class 18: largest b 68", set(ten_table) == {(18, 18), (18, 19)} and max(v[2] for v in ten_table.values()) == 68)
check("largest |f| for each pair of class sizes as in the logs of program E",
      all(LARGEST[(9, *k)] == v[1] for k, v in nine_table.items()) and all(ten[(10, *k)] == v[1] for k, v in ten_table.items()))
undecided = [x for x in nine_text.splitlines() if x.startswith("  not certified: ")]
again = [list(map(int, x.split(" rows ")[1].split())) for x in undecided]
groups = betti([(int(x.split()[2]), rows) for x, rows in zip(undecided, again)])
check("the six undecided graphs of rank 9, computed again over the integers: free, in two neighbouring degrees",
      len(groups) == 6 and all(rank2(rows) == 9 for rows in again) and all(len(h) == 2 and max(h) - min(h) == 1 for h in groups))
best = re.search(r"18 18 f=68 b=68 wedge H=9:68, rows ([\d ]+)", ten_text)
best = list(map(int, best.group(1).split()))
check("the stored graph of rank 10 with b = 68, computed again: rank 10, |f| = 68, homology free of rank 68 in one degree",
      len(best) == 18 and rank2(best) == 10 and abs(f_fast(full(18, best), (1 << 36) - 1)) == 68 and betti([(18, best)]) == [{9: 68}])
q = subprocess.run([sys.executable, "-I", os.path.join(ROOT, *H9, "referee", "D17_bounds.py"), ROOT], capture_output=True, text=True)
check("the bounds b <= 37 and b <= 63 from the corollary on class sizes: the referee's script gives its stored output",
      q.returncode == 0 and q.stdout.strip() == read(*H9, "referee", "results", "D17_bounds.out").strip())
check("2 * 44 <= 89, 2 * 72 <= 144 and 2 * 116 <= 233", (2 * 44 <= FIB[11], 2 * 72 <= FIB[12], 2 * 116 <= FIB[13]) == (True,) * 3)
for name, number in (("D17_compare_rank9_16.out", 986286), ("D17_compare_rank10_18.out", 12905638)):
    check(f"stored comparison of programs C and E: the same {number:,} graphs, no torsion",
          f"all: {number} {number}, only E 0, only C 0, other f 0, torsion 0" in read(*H9, "referee", "results", name))
NUMBERS += [986286, 12905638, 211490, 258102]

# ------------------------------------------------ 7e. homology for rank 11, from the stored logs

print("--- 7e. Homology for rank 11 with a smaller class of 20 vertices (stored logs)")


def log11(name):
    """The parts of one of the two searches: part -> (steps, graphs found, {size of the larger class: (found, different, largest bound)})."""
    parts, table, times = {}, {}, collections.Counter()
    for w in map(str.split, read(*H11, "results", name).splitlines()):
        if w[0] == "T":
            table[int(w[3])] = tuple(map(int, w[4:7]))
        elif w[0] == "end":
            times[int(w[1])] += 1
            parts[int(w[1])] = int(w[3]), int(w[5]), table
            table = {}
    return parts, bool(parts) and set(times.values()) == {1} and set(parts) == set(range(len(parts))) and not table


def total11(parts, m, column):
    return sum(t[m][column] for _, _, t in parts.values() if m in t)


def exact11(name):
    """Lines of the exact programs: rows -> (n, m, |f|, b, homology)."""
    out = {}
    for x in read(*H11, "results", name).splitlines():
        hit = re.search(r"(\d+) (\d+) f=(\d+) b=(\d+) H=([\d:,]*)(.*) rows ([\d ]+)$", x)
        if hit:
            out[tuple(map(int, hit[7].split()))] = tuple(map(int, hit.groups()[:4])) + (hit[5].strip(","), hit[6].strip())
    return out


logC, completeC = log11("logC.txt")
logE, completeE = log11("logE.txt")
check("rank 11: every one of the 13,580 trees of program C and of the 4,096 parts of program E once",
      completeC and completeE and len(logC) == 13580 == int(read(*H11, "results", "trees11-21").split("\n", 1)[0]) and len(logE) == 4096)
check("rank 11: the numbers of graphs found and of the parts agree inside both logs",
      all(h == sum(v[0] for v in t.values()) for log in (logC, logE) for _, h, t in log.values()))
subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", "-pthread", os.path.join(ROOT, *H11, "circle-graphs", "src", "merge.cpp"), "-o", at("merge11")], check=True)
q = subprocess.run([at("merge11"), os.path.join(ROOT, *H11, "results", "package-run", "h11.txt")], capture_output=True, text=True)
old = read(*H11, "results", "package-run", "merge.txt")
check("rank 11: the output of the faster version of E, added up and checked again, gives the stored table, which is complete",
      q.returncode == 0 and q.stdout.strip() == old.strip() and old.strip().splitlines()[-1].startswith("COMPLETE"))
first_run, table = {}, {}
for w in map(str.split, read(*H11, "results", "package-run", "h11.txt").splitlines()):
    if w[:1] == ["T"]:
        table[int(w[2])] = int(w[3])
    elif w[:1] == ["end"]:
        first_run[int(next(x for x in w if x.startswith("part="))[5:])], table = table, {}
check("rank 11: the search of E, run a second time for the comparison, finds the same number of graphs in each part",
      first_run == {k: {m: v[0] for m, v in t.items()} for k, (_, _, t) in logE.items()})
lists11 = {}
for x in read(*H11, "results", "compare.txt").splitlines():
    hit = re.fullmatch(r"size (\d+): first \d+ files, (\d+) entries, (\d+) different, checksum (\w+); second \d+ files, (\d+) entries, (\d+) different, "
                       r"checksum (\w+); only first (\d+), only second (\d+)", x)
    lists11[int(hit[1])] = hit.groups()[1:]
check("rank 11: C and E have the same graphs, with equal check sums and none on only one list", set(lists11) == {20, 21} and all(
      v[1] == v[4] and v[2] == v[5] and v[6:] == ("0", "0") for v in lists11.values()))
check("rank 11: the comparison read as many entries as the parts wrote",
      all((int(v[0]), int(v[3])) == (total11(logC, m, 1), total11(logE, m, 1)) for m, v in lists11.items()))
number11 = {m: int(v[1]) for m, v in lists11.items()}
largest11 = {m: eleven_table[20, m][2] for m in (20, 21)}
bound11 = max(v[2] for _, _, t in logC.values() for v in t.values())
check("rank 11: the upper bound for b, computed for the list of C, is not larger than the largest b which E found, for both class sizes",
      all(max(t[m][2] for _, _, t in logC.values() if m in t) == largest11[m] for m in (20, 21)) and bound11 == max(largest11.values()))
q = subprocess.run([sys.executable, "-I", os.path.join(ROOT, *H11, "src", "D22_bounds.py"), ROOT], capture_output=True, text=True)
middle = q.stdout.partition("\nB. ")[2].partition("\nC. ")[0]
bounds11 = {tuple(map(int, x[:2])): int(x[2]) for x in re.findall(r"^  m_h\((\d+), (\d+)\) <= (\d+)", middle, re.M)}
check("rank 11: the bounds from the corollary on class sizes, computed again, give the stored output",
      q.returncode == 0 and q.stdout.strip() == read(*H11, "results", "D22_bounds.out").strip() and len(bounds11) == 5)
check("genus 12: b <= 63 + 42 = 105 for smaller classes, b <= 110 for 20 vertices, and max(144 + 89, 2 * 110) = 233",
      bounds11[11, 19] == bounds11[10, 17] + bounds11[9, 16] == 105 and max(FIB[12] + FIB[11], 2 * max(bounds11[11, 19], *largest11.values())) == 233 == FIB[13])
sample = [re.match(r"(\d+) [\d.]+ user(?: (\d+) nodes)?(?:.*hits (\d+))?", x) for x in read(*H11, "results", "sample-unchanged-C.txt").splitlines()]
done = {int(x[1]): (int(x[2]), int(x[3] or 0)) for x in sample if x[2]}
check("rank 11: the unchanged program C has the same number of steps and of graphs for every finished sample tree (15,865,572 and 1,913,326 together)",
      all(logC[k][:2] == v for k, v in done.items()) and tuple(map(sum, zip(*done.values()))) == (15865572, 1913326))
planar = re.findall(r": (\d+), planar \d+, different answers (\d+)", read(*H11, "results", "planar_test.out"))
check("stored comparison of the two tests for planarity: no different answer", len(planar) == 2 and all(x[1] == "0" for x in planar))
nine11 = re.findall(r"(\d+) different, checksum (\w+); second .* (\d+) different, checksum (\w+); only first 0, only second 0", read(*H11, "results", "compare-rank9.txt"))
check("rank 9, smaller class 16: the two faster versions give the same 986,286 graphs", len(nine11) == 2 and all(x[:2] == x[2:] for x in nine11)
      and sum(int(x[0]) for x in nine11) == 986286)
printed = {}
for w in map(str.split, read(*H11, "results", "package-run", "h11.txt").splitlines()):
    if w[:1] in (["G"], ["X"]):
        printed[tuple(map(int, w[-int(w[2]):]))] = tuple(map(int, w[1:5])) + (w[6].strip(","),)
exact, boundary = exact11("exact-all-printed.out"), exact11("D11-largest-and-open.txt")
check("rank 11: integral homology of the printed graphs, by two other programs: the Betti numbers of E, and no torsion",
      len(exact) == 2399 and all(printed[k] == v[:5] and "bound=" in v[5] for k, v in exact.items())
      and len(boundary) == 19 and all(v[5] == "Z=unit" for v in boundary.values()) and all(v == printed[k] for k, v in ((k, v[:5]) for k, v in boundary.items()) if k in printed))
best = list(max(exact, key=lambda k: exact[k][3]))
whole11 = full(20, best)
parts11, left = [], set(range(len(whole11)))                           # the components, as pairs (vertices below 20, rows)
while left:
    piece, todo = set(), [min(left)]
    while todo:
        v = todo.pop()
        if v not in piece:
            piece.add(v)
            todo += [w for w in range(len(whole11)) if whole11[v] >> w & 1]
    left -= piece
    columns = sorted(v for v in piece if v < 20)
    parts11.append((len(columns), [sum(1 << i for i, y in enumerate(columns) if best[v - 20] >> y & 1) for v in sorted(piece) if v >= 20]))
joined = {-1: 1}
for h in betti(parts11):                                               # the homology of a join, over a field
    joined = {i + j + 1: joined[i] * h[j] for i in joined for j in h} if len(joined) == len(h) == 1 else {}
check("rank 11: the graph with b = 110, computed again: rank 11, |f| = 110, components with 3 + 3 and 17 + 17 vertices, homology of rank 110 in one degree",
      len(best) == 20 and rank2(best) == 11 and abs(f_fast(whole11, (1 << 40) - 1)) == 110
      and sorted((n, len(rows)) for n, rows in parts11) == [(3, 3), (17, 17)] and joined == {10: 110})
flags = ["-O3", "-march=native", "-std=c++20"] + ["-I" + os.path.join(ROOT, *x) for x in ((*H9, "referee"), LC, (*H11, "circle-graphs", "include"))]
for name in ("C", "E"):
    subprocess.run(["g++", *flags, os.path.join(ROOT, *H11, "src", f"D22_{name}.cpp"), "-o", at(name + "11")], check=True)
os.mkdir(at("keys11"))
shutil.copy(os.path.join(ROOT, *H11, "results", "trees11-21"), at("trees11-21"))
again11 = {}
for name, command, parts in (("C", [at("C11"), "11", "20", "{}", "100000", at("keys11")], (72, 2296, 8672, 10531)),
                             ("E", [at("E11"), "11", "20", "4096", "{}", "4096", at("keys11")], (0, 1, 2047, 4095))):
    lines = []
    for part in parts:
        subprocess.run([x.format(part) for x in command] + [at(f"again{name}{part}")], check=True, env={**os.environ, "Q_TREES": at("trees11"), "D22_BOUND": "1"})
        lines += [re.sub(r" seconds .*", "", x) for x in open(at(f"again{name}{part}")).read().splitlines() if x]
    log = collections.Counter(re.sub(r" seconds .*", "", x) for x in read(*H11, "results", f"log{name}.txt").splitlines())
    if name == "E":                                                    # the recorded run of E did not compute the bound for b
        lines = [re.sub(r"^(T .*) \d+$", r"\1 0", x) for x in lines]
    again11[name] = len(lines) >= 8 and all(log[x] == 1 for x in lines)
check("rank 11: four trees with program C and four parts with program E, run again, give the stored lines", again11 == {"C": True, "E": True})
spell = lambda n: f"{n:,}".replace(",", "{,}")
SAYS += [(f"For $r=12$ we need $\\mb(11,20)\\le{FIB[13] // 2}$.", 1),
         (f"and $\\mb(9,16)={bounds11[9, 16]}$, every graph in $\\mathcal L(11)$ whose smaller class has at most $19$ vertices has $b\\le{bounds11[10, 17]}+{bounds11[9, 16]}={bounds11[11, 19]}$", 1),
         (f"give the same ${spell(sum(number11.values()))}$ graphs", 1),
         (f"There are ${spell(number11[20])}$ graphs with classes of $20$ and $20$ vertices, where the largest $b$ is ${largest11[20]}$, "
          f"and ${spell(number11[21])}$ with classes of $20$ and $21$ vertices, where it is ${largest11[21]}$.", 1),
         (f"it is never larger than ${bound11}$. Hence $\\kb(12)=F_{{13}}={max(FIB[12] + FIB[11], 2 * bound11)}$.", 1),
         (f"for all ${spell(int(planar[0][0]))}$ labelled graphs with $6$ or $7$ points and for ${spell(int(planar[1][0]))}$ random graphs", 1),
         (f"on ${len(sample)}$ sample trees with a time limit. It finished ${len(done)}$ of them", 1),
         (f"of the graph with $b={bound11}$ again", 1),
         ("$F_{g+1}$ for $g\\le12$ (by computer for $g\\ge6$)", 2), ("for $6\\le r\\le12$.", 1), ("at most $F_{g+1}$ if $g\\le12$", 1),
         ("If $g\\le9$, then, by computation, the potential extreme groups over the integers are free.", 1)]

# ------------------------------------------------ 8. compare with the text

print("--- 7f. The stored files")
wanted = dict(reversed(x.split("  ", 1)) for x in read("code", "SHA256SUMS").splitlines())
present = {os.path.relpath(os.path.join(d, f), os.path.join(ROOT, "code")) for d, _, fs in os.walk(os.path.join(ROOT, "code")) for f in fs} - {"SHA256SUMS"}
wrong = sorted(set(wanted) - present) + sorted(f for f in present & set(wanted)
                                               if hashlib.sha256(open(os.path.join(ROOT, "code", f), "rb").read()).hexdigest() != wanted[f])
check(f"all {len(wanted)} files in the folder code have the stored check sums" + "".join(f"; missing or changed: {f}" for f in wrong), bool(wanted) and not wrong)
print("   files without a check sum:", sorted(present - set(wanted)))

print("--- 8. The text of paper.tex")
target = os.path.join(HERE, "paper.tex")
if os.path.exists(target):
    text = open(target).read()
    for name, body in BLOCKS.items():
        pattern = re.compile(r"(% BEGIN GENERATED " + re.escape(name) + r"\n)(.*?)(\n?% END GENERATED " + re.escape(name) + r"\n)", re.S)
        hit = pattern.search(text)
        if hit and "--write" in sys.argv:
            text = pattern.sub(lambda m: m.group(1) + body + "\n" + m.group(3).lstrip("\n"), text)
            hit = pattern.search(text)
        check(f"block '{name}' in paper.tex", bool(hit) and hit.group(2).strip() == body.strip())
    if "--write" in sys.argv:
        open(target, "w").write(text)
    plain = " ".join(text.split())
    for phrase, times in SAYS:
        check(f"paper.tex says {phrase} ({times} times)", plain.count(phrase) == times)
    for number in NUMBERS:
        check(f"paper.tex prints {number:,}", f"{number:,}".replace(",", "{,}") in text or str(number) in text)
else:
    print("   paper.tex is not there yet")
    print(BLOCKS)
if skipped:
    print(f"\n{len(skipped)} checks were SKIPPED, because the public table of links is not in this folder; README.md says where to get it")
print("\nALL CHECKS PASSED" if not failures else "\nFAILED: " + "; ".join(failures))
sys.exit(bool(failures))
