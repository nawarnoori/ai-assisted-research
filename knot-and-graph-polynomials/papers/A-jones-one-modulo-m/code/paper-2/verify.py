# Paper A uses this for an earlier script that verify.py runs; it checks the braids, the HOMFLY-PT polynomials and the glued knots (Theorems A, B and C). How to run it: see README.md of the paper folder.
"""Recompute every explicit claim of paper-2/paper.tex about an explicit knot or braid.

Run from the project folder (at most 2 cores, the project mounted read-only):

  docker run --rm --cpus=2 -v "$PWD":/work:ro -v "$PWD/paper-2":/p \
      sagemath/sagemath:latest sage -python /p/verify.py

With --write the script also rewrites the blocks of paper.tex that lie between the lines
"%BEGIN GENERATED name" and "%END GENERATED name". Without it, it checks that those blocks
are exactly what it would write, so that no number in the paper was typed by hand.

Polynomials are computed by Regina 7.4 (shipped in knot-tables/pylib) and, for knots small
enough, again by SageMath. The HOMFLY-PT polynomial of a 4-braid is also computed by our
own Hecke algebra code below, which is the mechanism of the proof in Section 3.
Every check prints PASS or FAIL; the script exits with code 1 if any check fails.
"""
import ast
import csv
import itertools
import json
import math
import multiprocessing
import re
import sys
import textwrap
import time
from pathlib import Path

# The folder above the folder of this script holds knot-tables, data, found and vendor.
WORK = Path(__file__).absolute().parent.parent
sys.path.insert(0, str(WORK / "knot-tables" / "pylib"))
sys.path.insert(0, str(WORK / "knot-tables"))
import regina  # noqa: E402
from sage.all import (ZZ, GF, LaurentPolynomialRing, PolynomialRing, Matrix, identity_matrix,  # noqa: E402
                      BraidGroup, Link, factor, FractionField)
import twist_family  # noqa: E402  (project code: decodes knot signatures into crossings)
import build_twisted  # noqa: E402  (project code: numbers the arcs of a diagram along the knot)

PAPER = Path(__file__).absolute().parent / "paper.tex"
START = time.time()
FAILURES = []
BLOCKS = {}
MACROS = {}

R2 = LaurentPolynomialRing(ZZ, "a,z")
A, Z = R2.gens()
DELTA = (A ** -1 - A) * Z ** -1          # the HOMFLY-PT polynomial of the two-component unlink
RT = LaurentPolynomialRing(ZZ, "t")
T = RT.gen()
RX = LaurentPolynomialRing(ZZ, "x,y")    # Regina's variables for homflyAZ


def tt(name):
    """A table name in typewriter type, with underscores escaped for LaTeX."""
    return "\\texttt{" + name.replace("_", "\\_") + "}"


def verbatim(lines):
    return "\\begin{verbatim}\n" + "\n".join(lines) + "\n\\end{verbatim}"


def check(name, ok, detail=""):
    """Record and print the outcome of one check."""
    print(f"[{time.time() - START:7.1f}s] {'PASS' if ok else 'FAIL'}: {name}{'; ' + detail if detail else ''}",
          flush=True)
    if not ok:
        FAILURES.append(name)
    return ok


def skip(text, table):
    """Report checks that are left out because a table made by other people is not included."""
    print(f"SKIPPED {text}: {table} is not included (see README.md of the paper folder)", flush=True)


# These three lists hold names and signatures from B. Burton's census of knots and are not included. Without them the script
# takes the signatures that the paper prints, and skips the checks that need the other knots.
RECORDED, TANGLES, CHAINS = (WORK / "knot-tables" / name for name in
                             ("homfly/recorded.csv", "twist/tangles_recorded.csv", "twist/chain_candidates.csv"))
NOT_COMPUTED = []


def printed_block(name):
    return re.search(rf"%BEGIN GENERATED {name}\n(.*?)%END GENERATED {name}\n", PAPER.read_text(), re.S).group(1)


# ---------------------------------------------------------------- polynomials from Regina

def parse_regina(text, ring):
    """Turn Regina's printed Laurent polynomial (for example 'x^-2 y^2 - 2 x^-2') into an
    element of a SageMath ring with the same variable names."""
    if text.strip() == "0":
        return ring(0)
    s = re.sub(r"\^(-?\d+)", r"**(\1)", text)
    s = re.sub(r"(?<=[\w\)]) (?=[\w\(])", "*", s)
    return ring(eval(s, {}, {str(g): g for g in ring.gens()}))


def jones(link):
    """Jones polynomial in t. Regina prints it in x = t^(1/2); knots have only even powers."""
    rx = LaurentPolynomialRing(ZZ, "x")
    p = parse_regina(str(link.jones()), rx)
    d = p.dict()
    assert all(e % 2 == 0 for e in d), "odd power of t^(1/2) in the Jones polynomial of a knot"
    return sum(int(c) * T ** (int(e) // 2) for e, c in d.items())


def homfly(link):
    """HOMFLY-PT polynomial in our convention a^-1 P(L+) - a P(L-) = z P(L0), P(unknot) = 1.
    Regina's homflyAZ uses x for our a^-1 and y for our z (checked on the trefoil below)."""
    p = parse_regina(str(link.homflyAZ()), RX)
    return sum(int(c) * A ** (-int(e[0])) * Z ** int(e[1]) for e, c in p.dict().items())


def modulus(poly):
    """The largest m such that poly is 1 modulo m (0 if poly is exactly 1)."""
    d = dict((poly - 1).dict())
    vals = [int(c) for c in d.values() if c]
    return math.gcd(*vals) if vals else 0


def jones_of_homfly(p):
    """The substitution a = t, z = t^(1/2) - t^(-1/2), done in the ring of t^(1/2)."""
    rs = LaurentPolynomialRing(ZZ, "s")
    s = rs.gen()
    q = sum(int(c) * s ** (2 * int(e[0])) * (s - s ** -1) ** int(e[1]) for e, c in p.dict().items())
    d = q.dict()
    assert all(e % 2 == 0 for e in d)
    return sum(int(c) * T ** (int(e) // 2) for e, c in d.items())


def span(poly):
    e = list(poly.dict())
    return max(e) - min(e)


# ---------------------------------------------------------------- diagrams

def braid_pd(word, strands):
    """PD code of the closure of a braid, read top to bottom; letter i > 0 is a positive
    crossing of strands i, i+1. Arcs are numbered consecutively along each component, as
    Regina's PD reader expects. Strands that meet no crossing are not included; the second
    return value counts them."""
    n = len(word)
    inn, out = {}, {}
    seen = set()
    label = 0
    touched = {abs(l) - 1 for l in word} | {abs(l) for l in word}
    free = [p for p in range(strands) if p not in touched]
    for start in range(strands):
        if start in free or (0, start) in seen:
            continue
        pos, lev = start, 0
        first = label + 1
        while True:
            seen.add((lev, pos))
            i = abs(word[lev]) - 1
            if pos in (i, i + 1):
                label += 1
                inn[(lev, pos - i)] = label
                pos = 2 * i + 1 - pos
                out[(lev, pos - i)] = label + 1
            lev += 1
            if lev == n:
                lev = 0
                if pos == start:
                    break
        # the last arc of the component closes up onto its first arc
        for key, v in out.items():
            if v == label + 1:
                out[key] = first
    code = []
    for k, l in enumerate(word):
        tl, tr, bl, br = inn[k, 0], inn[k, 1], out[k, 0], out[k, 1]
        code.append([tl, bl, br, tr] if l > 0 else [tr, tl, bl, br])
    return code, len(free)


def link_of_braid(word, strands=4):
    code, free = braid_pd(word, strands)
    assert free == 0
    return regina.Link.fromPD(code)


def components_of_permutation(word, strands=4):
    perm = list(range(strands))
    for l in word:
        i = abs(l) - 1
        perm[i], perm[i + 1] = perm[i + 1], perm[i]
    seen, count = set(), 0
    for p in range(strands):
        if p not in seen:
            count += 1
            while p not in seen:
                seen.add(p)
                p = perm[p]
    return count


def link_of_signature(sig):
    return regina.Link.fromKnotSig(sig)


def code_of_signature(sig):
    """PD code of a knot signature, crossings in the order of twist_family.decode, which is
    the order the gluing scripts use when they name a crossing by its index."""
    crossings, _ = twist_family.decode(sig)
    return build_twisted.planar_diagram_code(crossings)


def regina_from_code(code, only=None):
    """Regina's link for a PD code. Regina renumbers the arcs, so check that its crossing i
    is crossing i of the code: changing it must give the same Jones polynomial as exchanging
    the strands of entry i of the code."""
    import homfly_glue
    link = regina.Link.fromPD([list(c) for c in code])
    arcs = 2 * len(code)
    for i in (range(len(code)) if only is None else only):
        swapped = [homfly_glue.exchanged(tuple(c), arcs) if n == i else tuple(c) for n, c in enumerate(code)]
        assert jones(changed(link, [i])) == jones(regina.Link.fromPD([list(c) for c in swapped])), \
            "Regina's crossing order differs from the PD code"
    return link


def is_unknot(link):
    """A true unknot test: simplify, and if crossings remain, test whether the complement
    is a solid torus."""
    k = regina.Link(link)
    k.intelligentSimplify()
    if k.size() == 0:
        return True
    c = k.complement()
    c.intelligentSimplify()
    return c.isSolidTorus()


def changed(link, indices):
    k = regina.Link(link)
    for i in indices:
        k.change(k.crossing(i))
    return k


def opened_against_orientation(link, index):
    """The knot obtained by smoothing crossing `index` against the orientation. If the knot
    reads c X c Y in oriented Gauss code, the result reads X followed by Y backwards. A
    passage whose crossing has exactly one passage in Y changes its left/right mark."""
    tokens = link.orientedGauss().split()
    num = lambda tok: int(tok[2:])
    first = [k for k, tok in enumerate(tokens) if num(tok) == index + 1]
    tokens = tokens[first[0]:] + tokens[:first[0]]
    second = [k for k, tok in enumerate(tokens) if num(tok) == index + 1][1]
    x, y = tokens[1:second], tokens[second + 1:]
    in_y = {}
    for tok in y:
        in_y[num(tok)] = in_y.get(num(tok), 0) + 1
    flip = lambda tok: tok[0] + ("<" if tok[1] == ">" else ">") + tok[2:]
    y = [flip(tok) if in_y.get(num(tok), 0) == 1 else tok for tok in reversed(y)]
    x = [flip(tok) if in_y.get(num(tok), 0) == 1 else tok for tok in x]
    # Regina wants the crossings numbered 1, 2, ... without a gap.
    labels = {n: k + 1 for k, n in enumerate(sorted({num(tok) for tok in x + y}))}
    return regina.Link.fromOrientedGauss(" ".join(tok[:2] + str(labels[num(tok)]) for tok in x + y))


def linking_after_oriented_smoothing(link, index):
    k = regina.Link(link)
    k.resolve(k.crossing(index))
    assert k.countComponents() == 2
    return k.linking()


def mirror_of(link):
    k = regina.Link(link)
    k.changeAll()
    return k


# ---------------------------------------------------------------- the Hecke algebra H_4

PERMS = list(itertools.permutations(range(4)))
RZ = LaurentPolynomialRing(ZZ, "zz")
ZZV = RZ.gen()


def times_s(w, i):
    w = list(w)
    w[i], w[i + 1] = w[i + 1], w[i]
    return tuple(w)


def length(w):
    return sum(1 for a in range(4) for b in range(a + 1, 4) if w[a] > w[b])


def hecke_word(word):
    """The image of a braid in H = Z[z^+-1][B_4]/(g_i - g_i^-1 = z), as coefficients in the
    basis g_w of positive permutation braids. g_w g_i = g_{w s_i} if the length goes up,
    and g_{w s_i} + z g_w if it goes down; g_i^-1 = g_i - z."""
    vec = {tuple(range(4)): RZ(1)}
    for l in word:
        i = abs(l) - 1
        new = {}
        for w, c in vec.items():
            ws = times_s(w, i)
            new[ws] = new.get(ws, 0) + c
            if length(ws) < length(w):
                new[w] = new.get(w, 0) + ZZV * c
            if l < 0:
                new[w] = new.get(w, 0) - ZZV * c
        vec = {w: c for w, c in new.items() if c != 0}
    return vec


def reduced_words():
    words = {tuple(range(4)): []}
    frontier = [tuple(range(4))]
    while frontier:
        nxt = []
        for w in frontier:
            for i in range(3):
                ws = times_s(w, i)
                if ws not in words and length(ws) > length(w):
                    words[ws] = words[w] + [i + 1]
                    nxt.append(ws)
        frontier = nxt
    return words


REDUCED = reduced_words()


def phi_basis():
    """Phi(g_w) = a^-l(w) P(closure of the positive permutation braid of w)."""
    out = {}
    for w, word in REDUCED.items():
        if not word:
            out[w] = DELTA ** 3
            continue
        code, free = braid_pd(word, 4)
        out[w] = A ** (-len(word)) * homfly(regina.Link.fromPD(code)) * DELTA ** free
    return out


def homfly_by_hecke(word, phi):
    """P(closure of word) = a^e(word) * sum_w c_w(z) Phi(g_w)."""
    vec = hecke_word(word)
    e = sum(1 if l > 0 else -1 for l in word)
    total = sum(R2(c.subs(zz=Z)) * phi[w] for w, c in vec.items()) if vec else R2(0)
    return A ** e * total, vec


def same_mod(vec1, vec2, m):
    keys = set(vec1) | set(vec2)
    for w in keys:
        d = RZ(vec1.get(w, 0) - vec2.get(w, 0))
        if any(int(c) % m for c in d.dict().values()):
            return False
    return True


# ---------------------------------------------------------------- the five representations

RS = LaurentPolynomialRing(ZZ, "s")
S = RS.gen()


def burau(i, s):
    """Reduced Burau matrices as in the MagmaCheck.m file of Gibson, Williamson and Yacobi."""
    if i == 1:
        return Matrix(s.parent(), [[-s ** 2, -s, 0], [0, 1, 0], [0, 0, 1]])
    if i == 2:
        return Matrix(s.parent(), [[1, 0, 0], [-s, -s ** 2, -s], [0, 0, 1]])
    return Matrix(s.parent(), [[1, 0, 0], [0, 1, 0], [0, -s, -s ** 2]])


def burau3(i, s):
    """Reduced Burau of B_3, used for B_4 through sigma_3 -> sigma_1."""
    if i in (1, 3):
        return Matrix(s.parent(), [[-s ** 2, -s], [0, 1]])
    return Matrix(s.parent(), [[1, 0], [-s, -s ** 2]])


def five_reps(field):
    s = field(S) if field is not RS else S
    reps = [
        lambda i: Matrix(field, [[s]]),
        lambda i: Matrix(field, [[-s ** -1]]),
        lambda i: -s ** -1 * burau(i, s),
        lambda i: s * burau(i, s ** -1),
        lambda i: -s ** -1 * burau3(i, s),
    ]
    return reps


# ---------------------------------------------------------------- the checks

# The braids of Maria and Queffelec, arXiv 2512.06142, Appendix C, Examples 28, 29 and 30, copied by
# a program from the text of the PDF: (letters of s^-1, power of the half twist, positive word b).
# The braid is s^-1 Delta^-power b; a digit i stands for sigma_i.
MQ_BRAIDS = {
    2: ([-1, -3, -2], 6,
        "123323231312231223131221212331"
        "223131312"),
    3: ([-2, -1], 14,
        "213212331223312211233233231312"
        "212331222131222313122123312233"
        "23131223312231321233122312"),
    4: ([-1, -3], 15,
        "231312233212122123312231313122"
        "313122231312231313122332121221"
        "233122312231312231321233122313"
        "12"),
}


def inverse(word):
    return [-l for l in reversed(word)]


def mq_word(m):
    """The braid of Maria and Queffelec for the modulus m, written out as a word."""
    prefix, power, positive = MQ_BRAIDS[m]
    return prefix + inverse([1, 2, 3, 1, 2, 1]) * power + [int(c) for c in positive]


def word_lines(word):
    """A braid word broken into lines of at most 75 characters, which fit the page."""
    return textwrap.wrap(" ".join(map(str, word)), 75, break_on_hyphens=False)


def check_conventions():
    tre = regina.Link.fromPD(braid_pd([1, 1, 1], 2)[0])
    check("positive braid letter gives a positive crossing", tre.writhe() == 3)
    check("HOMFLY-PT of the positive trefoil is 2a^2 - a^4 + a^2 z^2 in our convention",
          homfly(tre) == 2 * A ** 2 - A ** 4 + A ** 2 * Z ** 2)
    check("Jones polynomial of the positive trefoil is t + t^3 - t^4", jones(tre) == T + T ** 3 - T ** 4)
    check("a = t, z = t^1/2 - t^-1/2 turns HOMFLY-PT into Jones on the trefoil",
          jones_of_homfly(homfly(tre)) == jones(tre))


def check_hecke_and_reps():
    """The algebraic facts in the proof of Theorem 3.x."""
    reps = five_reps(RS)
    ok = True
    zval = S - S ** -1
    for rho in reps:
        g = [rho(i) for i in (1, 2, 3)]
        one = identity_matrix(RS, g[0].nrows())
        ok &= all(x * x == zval * x + one for x in g)
        ok &= g[0] * g[1] * g[0] == g[1] * g[0] * g[1] and g[1] * g[2] * g[1] == g[2] * g[1] * g[2]
        ok &= g[0] * g[2] == g[2] * g[0]
    check("each of the five matrices assignments satisfies g^2 = z g + 1 and the braid relations", ok)
    rows = []
    for w in PERMS:
        row = []
        for rho in reps:
            mat = identity_matrix(RS, rho(1).nrows())
            for i in REDUCED[w]:
                mat = mat * rho(i)
            row += list(mat.list())
        rows.append(row)
    ok = all(burau(i, S) * burau(i, S ** -1) == identity_matrix(RS, 3) for i in (1, 2, 3))
    check("B(sigma_i)^-1 is B(sigma_i) with s replaced by 1/s", ok)
    poly = PolynomialRing(ZZ, "s")
    shift = 24 * 6

    def as_poly(e):
        # every entry has exponents >= -6, so s^6 times it is a polynomial
        return sum((int(c) * poly.gen() ** (int(k) + 6) for k, c in RS(e).dict().items()), poly(0))
    big = Matrix(poly, [[as_poly(e) for e in r] for r in rows])
    det = big.det()
    f = factor(det)
    lead, low = det.leading_coefficient(), [c for c in det.list() if c][0]
    check("the 24 x 24 matrix of the five representations on the basis g_w has determinant with first and last "
          "coefficient +-1", abs(int(lead)) == 1 and abs(int(low)) == 1, f"factorisation {f} (all entries multiplied by s^6)")
    sv = poly.gen()
    rest = det
    k = 0
    while rest % sv == 0:
        rest //= sv
        k += 1
    BLOCKS["determinant"] = "\\det \\Omega \\;=\\; " + latex_factor(factor(rest), k - shift)
    # permutations: B at s = 1 minus the identity has an entry +-1 unless w = 1
    good = True
    for w in PERMS:
        mat = identity_matrix(ZZ, 3)
        for i in REDUCED[w]:
            mat = mat * Matrix(ZZ, burau(i, RS(S)).apply_map(lambda e: e.subs(s=1)))
        diff = mat - identity_matrix(ZZ, 3)
        if REDUCED[w]:
            good &= any(abs(int(x)) == 1 for x in diff.list())
        else:
            good &= diff == 0
    check("Burau at s = 1 sends every non-trivial permutation to a matrix differing from 1 by an entry +-1, "
          "so B(k) = 1 modulo m forces k to be a pure braid", good)


def latex_factor(f, power):
    parts = [f"s^{{{power}}}"] if power else []
    unit = f.unit()
    for p, e in f:
        txt = str(p).replace("*", "")
        txt = re.sub(r"\^(\d+)", r"^{\1}", txt)
        parts.append(f"({txt})" + (f"^{{{e}}}" if e > 1 else ""))
    sign = "-" if unit == -1 else ""
    return sign + "".join(parts)


def gwy_braids():
    text = (WORK / "vendor/braids-project/MagmaCheck.m").read_text()
    block = text.split("braid_seqs :=", 1)[1].split("];", 1)[0]
    return [[int(x) for x in m.group(1).split(",")] for m in re.finditer(r"\[([-\d,\s]+)\]", block)]


def check_gwy():
    if not (WORK / "vendor/braids-project/MagmaCheck.m").exists():
        for n in (1, 2, 3):                       # third-party file, see LARGE-FILES.md
            print(f"SKIPPED braid {n} of Gibson-Williamson-Yacobi has reduced Burau matrix 1 modulo 5 "
                  f"(needs vendor/braids-project/MagmaCheck.m)")
        return None
    ring = LaurentPolynomialRing(GF(5), "s")
    s = ring.gen()
    mats = {i: burau(i, s) for i in (1, 2, 3)}
    inv = {i: mats[i].inverse() for i in (1, 2, 3)}
    braids = gwy_braids()
    for n, b in enumerate(braids, 1):
        m = identity_matrix(ring, 3)
        for l in b:
            m = m * (mats[l] if l > 0 else inv[-l])
        check(f"braid {n} of Gibson-Williamson-Yacobi ({len(b)} letters) has reduced Burau matrix 1 modulo 5",
              m == identity_matrix(ring, 3))
    return braids


def check_171(phi, braids):
    word = [int(x) for x in (WORK / "found/smallest_knot_171.txt").read_text().split()]
    record = json.loads((WORK / "found/smallest_knot_171.json").read_text())
    saved_word = record["braid_word"]
    saved_word = ast.literal_eval(saved_word) if isinstance(saved_word, str) else saved_word
    check("the braid word in smallest_knot_171.txt agrees with the JSON record",
          len(word) == int(record["crossings"]) and list(map(int, saved_word)) == word)
    check("its closure is a knot (one component)", components_of_permutation(word) == 1)
    link = link_of_braid(word)
    v = jones(link)
    saved = sum(int(c) * T ** int(e) for e, c in record["jones_polynomial"].items())
    check("Jones polynomial by Regina equals the recorded one", v == saved)
    check("Jones polynomial is 1 modulo 5 and not 1", modulus(v) % 5 == 0 and v != 1, f"largest modulus {modulus(v)}")
    t0 = time.time()
    p = homfly(link)
    check("HOMFLY-PT by Regina is 1 modulo 5 and not 1", modulus(p) % 5 == 0 and p != 1,
          f"largest modulus {modulus(p)}; {time.time() - t0:.0f} s")
    check("HOMFLY-PT is not 1 modulo 25", modulus(p) % 25 != 0)
    powers = [int(e[0]) for e in p.dict()]
    MACROS["aLow"], MACROS["aHigh"] = min(powers), max(powers)
    check("the powers of a in it span 6, so the Morton and Franks-Williams bound gives braid index 4",
          max(powers) - min(powers) == 6, f"from {min(powers)} to {max(powers)}")
    MACROS["expsumBig"] = sum(1 if l > 0 else -1 for l in word)
    check("the exponent sum of the braid is 3", MACROS["expsumBig"] == 3)
    B4 = BraidGroup(4)
    check("the products of s1, s2, s3 in the six orders are conjugate in B_4",
          all(B4(list(w)).is_conjugated(B4([1, 2, 3])) for w in itertools.permutations([1, 2, 3])))
    ph, vec = homfly_by_hecke(word, phi)
    check("HOMFLY-PT by our own Hecke algebra code equals Regina's", ph == p)
    check("a = t, z = t^1/2 - t^-1/2 turns this HOMFLY-PT into the Jones polynomial", jones_of_homfly(p) == v)
    # The construction: the 347-crossing braid of data/mod5_gwy1_commutator.json is
    # [(s1 s2)^3, k] s1 s2 s3 with k the first braid of Gibson, Williamson and Yacobi.
    big = json.loads((WORK / "data/mod5_gwy1_commutator.json").read_text())
    load = lambda x: json.loads(x) if isinstance(x, str) else x
    before = list(map(int, load(big["braid_word_before_shortening"])))
    shortened = list(map(int, load(big["braid_word"])))
    kappa = braids[0] if braids else None
    tt = [1, 2] * 3
    inv = lambda w: [-l for l in reversed(w)]
    k = (len(before) - 15) // 2
    kp = before[6:6 + k]
    B = BraidGroup(4)
    if kappa is None:
        print("SKIPPED the recorded commutator braid is (s1 s2)^3 k' (s1 s2)^-3 k'^-1 s1 s2 s3 with k' the first "
              "Gibson-Williamson-Yacobi braid; the number 324 of its letters is not checked "
              "(needs vendor/braids-project/MagmaCheck.m)")
    else:
        check("the recorded commutator braid is (s1 s2)^3 k' (s1 s2)^-3 k'^-1 s1 s2 s3, where k' equals the first "
              "Gibson-Williamson-Yacobi braid in B_4", before == tt + kp + inv(tt) + inv(kp) + [1, 2, 3] and B(kp) == B(kappa))
    check("this braid, and its shortened form, equal g_{s1 s2 s3} in the Hecke algebra modulo 5 (Theorem 3.x)",
          same_mod(hecke_word(before), hecke_word([1, 2, 3]), 5) and same_mod(hecke_word(shortened), hecke_word([1, 2, 3]), 5)
          and B(before) == B(shortened))
    lbig = link_of_braid(shortened)
    vbig = jones(lbig)
    check("its closure (347 crossings) has Jones polynomial 1 modulo 5 and not 1", modulus(vbig) % 5 == 0 and vbig != 1)
    MACROS["crossingsCommutator"] = len(shortened)
    # The 171-letter braid is not equal to that braid: the search that produced it also
    # conjugated and started from other braids of the same form. Record what can be checked.
    check("(information) the 171-letter braid is a different braid; its closure has a different Jones polynomial "
          "from the 347-crossing knot", B(word) != B(before) and vbig != v)
    ring = LaurentPolynomialRing(GF(5), "s")
    s5 = ring.gen()

    def rep(w, f, n):
        m = identity_matrix(ring, n)
        for l in w:
            m = m * (f(abs(l), s5) if l > 0 else f(abs(l), s5 ** -1))
        return m
    check("(consistency) modulo 5 the Burau and two-row matrices of the 171-letter braid have the characteristic "
          "polynomials of those of s1 s2 s3, as they must if it is conjugate to a braid of the form of Theorem 3.x",
          rep(word, burau, 3).charpoly() == rep([1, 2, 3], burau, 3).charpoly()
          and rep(word, burau3, 2).charpoly() == rep([1, 2, 3], burau3, 2).charpoly())
    c = link.size()
    MACROS.update({"crossingsBig": c, "spanBig": span(v), "lettersKappa": len(kappa) if kappa else 324,
                   "lettersBefore": len(before)})
    BLOCKS["braid171"] = verbatim(word_lines(word))
    return p


def check_small_homfly():
    have_list = RECORDED.exists()
    rows = list(csv.reader(open(RECORDED))) if have_list else []
    counts = {}
    smallest = {}
    if not have_list:
        sigs = dict(re.findall(r"^(\d\dnh_\d+)  (\S+)$", printed_block("sigs_small_homfly"), re.M))
        for m, name in re.findall(r"^(\d) & \\texttt\{([^}]*)\}", printed_block("table_small_homfly"), re.M):
            name = name.replace("\\_", "_")
            smallest.setdefault(int(m), []).append((int(name[:2]), name, sigs[name]))
    for name, sig, gj, gh in rows:
        n = int(name[:2])
        gh = int(gh)
        for m in (2, 3, 4, 5):
            if gh and gh % m == 0:
                counts[(m, n)] = counts.get((m, n), 0) + 1
                smallest.setdefault(m, []).append((n, name, sig))
    table = []
    for m in (2, 3, 4):
        nmin = min(x[0] for x in smallest[m])
        for n, name, sig in sorted(x for x in smallest[m] if x[0] == nmin):
            link = link_of_signature(sig)
            p = homfly(link)
            ok = modulus(p) % m == 0 and p != 1 and link.size() == n
            code = [list(map(int, c)) for c in link.pdData()]
            sp = Link(code).homfly_polynomial(normalization="az")
            check(f"{name}: HOMFLY-PT is 1 modulo {m}, not 1, by Regina", ok, f"largest modulus {modulus(p)}")
            table.append((m, name, n, modulus(p), sig, sp))
    # SageMath's own HOMFLY-PT: find its convention on the trefoil, then compare
    tre = regina.Link.fromPD(braid_pd([1, 1, 1], 2)[0])
    st = Link([list(map(int, c)) for c in tre.pdData()]).homfly_polynomial(normalization="az")
    ring = st.parent()
    sa, sz = ring.gens()

    def to_ours(sp, inv):
        return sum(int(c) * A ** ((-1 if inv else 1) * int(e[0])) * Z ** int(e[1]) for e, c in sp.dict().items())
    inv = None
    for choice in (False, True):
        if to_ours(st, choice) == homfly(tre):
            inv = choice
    check("SageMath's HOMFLY-PT convention matches ours on the trefoil after a -> a or a -> a^-1", inv is not None)
    for m, name, n, g, sig, sp in table:
        check(f"{name}: SageMath's HOMFLY-PT agrees with Regina's", to_ours(sp, inv) == homfly(link_of_signature(sig)))
    BLOCKS["table_small_homfly"] = "\n".join(f"{m} & {tt(name)} & {n} & {g} \\\\" for m, name, n, g, sig, sp in table)
    if not have_list:
        skip("the numbers of knots of the census with HOMFLY-PT polynomial 1 modulo 2, 3, 4 and 5, and that the printed knots are the smallest",
             "knot-tables/homfly/recorded.csv")
        NOT_COMPUTED.extend(["sigs_small_homfly", "table_census"])
        MACROS["homflyFiveCount"] = int(re.search(r"homflyFiveCount\}\{(\d+)\}", printed_block("macros")).group(1))
        return counts
    BLOCKS["sigs_small_homfly"] = verbatim([f"{name}  {sig}" for m, name, n, g, sig, sp in table])
    clines = []
    for m in (2, 3, 4):
        clines.append(f"{m} & " + " & ".join(str(counts.get((m, n), 0)) for n in range(13, 20)) + " \\\\")
    BLOCKS["table_census"] = "\n".join(clines)
    MACROS["homflyFiveCount"] = sum(counts.get((5, n), 0) for n in range(13, 20))
    check("no knot of at most 19 crossings in the recorded census has HOMFLY-PT 1 modulo 5",
          MACROS["homflyFiveCount"] == 0)
    return counts


def bracket_sign():
    """+1 or -1: the exponent sign that turns twist_family's Jones polynomial into ours,
    found on the trefoil."""
    crossings, signs = twist_family.decode("dabcabcv-")
    own = twist_family.jones_from_bracket(twist_family.bracket(crossings), sum(signs))
    v = jones(link_of_signature("dabcabcv-"))
    for sgn in (1, -1):
        if sum(c * T ** (sgn * e) for e, c in own.items()) == v:
            return sgn
    raise AssertionError("twist_family convention not recognised")


def sage_jones_with_limit(code, seconds):
    """SageMath's Jones polynomial of a PD code, or None if it takes longer than the limit. It runs
    in a child process that can be stopped safely. SageMath's own alarm() once left the script
    waiting for ever, because it can interrupt a memory allocation half way."""
    receiver, sender = multiprocessing.Pipe(duplex=False)
    child = multiprocessing.get_context("fork").Process(
        target=lambda: sender.send(build_twisted.jones_by_sage(code)))
    child.start()
    answer = receiver.recv() if receiver.poll(seconds) else None
    child.kill()
    child.join()
    return None if answer is None else sum(c * T ** e for e, c in answer.items())


def check_six():
    """The four knots with Jones polynomial 1 modulo 6 from Result 16 of results-draft.md."""
    sigs = [
        ("19nh_098441015", "xabcdefgedchijklamnkofgpqbrstijnlqpohuvtswuvwrmxvZKAAzb--9o-Zmm"),
        ("19nh_172105015", "yabcdefghijklmnopbqdirsjktuvopawvuxheqclmntsrxgfwxxjzmn1sBC8Z4HbG"),
        ("19nh_037518253", "xabcdefghijkgfedclmhinobpqkjrstuavswnmloutwrqpvxnLjlTYedaWC4--j"),
        ("19nh_035689157", "xabcdefghijklmnoplcqgharstuvkpmdqbvwifenojwutsrxMktPzzf7mp4Z1-p"),
    ]
    polys = []
    lines = []
    for parent, sig in sigs:
        link = link_of_signature(sig)
        v = jones(link)
        code = [list(map(int, c)) for c in link.pdData()]
        crossings, signs = twist_family.decode(sig)
        own = twist_family.jones_from_bracket(twist_family.bracket(crossings), sum(signs))
        own_v = sum(c * T ** (BRACKET_SIGN * e) for e, c in own.items())
        sage_v = sage_jones_with_limit(code, 120)
        ok = modulus(v) == 6 and v != 1
        check(f"knot for 6 from {parent} ({link.size()} crossings): Jones polynomial is 1 modulo 6, not 1 modulo 12 "
              f"or 18", ok, f"largest modulus {modulus(v)}")
        check(f"  the Kauffman bracket code of twist_family.py gives the same Jones polynomial", own_v == v)
        if sage_v is not None:
            check(f"  SageMath's Jones polynomial agrees with Regina's", sage_v == v)
        else:
            print("  (SageMath's Jones polynomial did not finish within 120 s; not used for this knot)")
        p = homfly(link)
        polys.append((p, v))
        lines.append((parent, link.size(), sig, modulus(v)))
    distinct = True
    for (p1, _), (p2, _) in itertools.combinations(polys, 2):
        mir = p2.subs(a=A ** -1)
        distinct &= p1 != p2 and p1 != mir
    check("the four knots for 6 have pairwise different HOMFLY-PT polynomials, also up to mirror image", distinct)
    BLOCKS["table_six"] = "\n".join(f"{k + 1} & {tt(parent)} & {n} & {g} \\\\" for k, (parent, n, sig, g) in enumerate(lines))
    BLOCKS["sigs_six"] = verbatim([f"({k + 1})  {sig}" for k, (parent, n, sig, g) in enumerate(lines)])
    MACROS["crossingsSix"] = min(link_of_signature(s).size() for _, s in sigs)
    MACROS["crossingsSixMax"] = max(link_of_signature(s).size() for _, s in sigs)


# ---------------------------------------------------------------- glued knots

def found_entries(path, kind):
    """Entries of the found/ text files: (title, PD code, recorded Jones polynomial)."""
    text = (WORK / path).read_text()
    out = []
    lines = text.splitlines()
    for k, line in enumerate(lines):
        if line.startswith(kind):
            pd = ast.literal_eval(lines[k + 1].strip()[3:])
            jl = lines[k + 2].strip()
            out.append((line, pd, jl))
    return out


def recorded_jones(text):
    d = ast.literal_eval(text.split("Jones", 1)[1].strip())
    return sum(int(c) * T ** int(e) for e, c in d.items())


def glued_knots():
    """Every glued knot named in the paper: (label, file, title prefix)."""
    entries = []
    for path, kind in (("found/small-knots/chain-joined.txt", "CHAIN"), ("found/small-knots/tree-joined.txt", "TREE"),
                       ("found/small-knots/mod12-and-16-from-pieces4.txt", "CHAIN"),
                       ("found/small-knots/mod6-joined.txt", "FOUND"), ("found/small-knots/mod9-joined.txt", "FOUND")):
        for title, pd, jl in found_entries(path, kind):
            entries.append((path, title, pd, jl))
    return entries


def check_glued(base_bounds):
    rows = {}
    for path, title, pd, jl in glued_knots():
        if "FOUND" in title and "turn 0" not in title:
            continue
        link = regina.Link.fromPD(pd)
        if link.countComponents() != 1:
            check(f"{title[:60]}: one component", False)
            continue
        v = jones(link)
        ok = v == recorded_jones(jl) and v != 1
        g = modulus(v)
        small = regina.Link(link)
        small.simplifyToLocalMinimum()  # deterministic, unlike intelligentSimplify
        rows.setdefault(g, []).append((len(pd), small.size(), title, path))
        check(f"{Path(path).name}: {title.split(':')[0][:70]}: {len(pd)} crossings, Jones 1 modulo {g}", ok)
        if "15nh_019788" in title and title.startswith("TREE"):
            p = homfly(link)
            check("  its HOMFLY-PT polynomial is 1 modulo 8 and not 1", modulus(p) % 8 == 0 and p != 1,
                  f"largest modulus {modulus(p)}")
    return rows


def same_crossings(link, other):
    """Two links with the same diagram but crossings numbered differently: all the ways to match
    the crossings of the first with those of the second, found by walking along the knot."""
    def passages(k):
        tokens = k.orientedGauss().split()
        return [(int(tok[2:]) - 1, tok[0]) for tok in tokens], [k.crossing(i).sign() for i in range(k.size())]
    (s1, e1), (s2, e2) = passages(link), passages(other)
    n = len(s1)
    maps = []
    for step in (1, -1):
        for shift in range(n):
            m = {}
            for k, (c, over) in enumerate(s1):
                d, over2 = s2[(shift + step * k) % n]
                if over != over2 or e1[c] != e2[d] or m.setdefault(c, d) != d:
                    break
            else:
                maps.append(m)
    assert maps, "the two diagrams are different"
    return maps


def check_rule_j():
    """The exact product formula of the gluing rule for the Jones polynomial."""
    sig1 = "qabcdbefghijaeklcdmingoklphnjmpoflBlQYa-Pzbac"     # 16nh_0267000, crossing 4
    sig2 = "pabcdefghijbcklminahmokdefglojnRKvLw-379V"         # 15nh_010865, crossing 3
    examples = []
    text = (WORK / "found/small-knots/mod6-joined.txt").read_text() + (WORK / "found/small-knots/mod9-joined.txt").read_text()
    lines = text.splitlines()
    table = {}
    if TANGLES.exists():
        for name, sig, *_ in csv.reader(open(TANGLES)):
            table.setdefault(name, sig)
    else:
        table = dict(re.findall(r"^(\d\dnh_\d+)  (\S+)$", printed_block("sigs_rule_j"), re.M))
        NOT_COMPUTED.append("sigs_rule_j")
        skip("the signatures of the two knots in the test of the gluing rule for V are those of the recorded list", "knot-tables/twist/tangles_recorded.csv")
    for k, line in enumerate(lines):
        m = re.match(r"FOUND g=(\d+): (\S+) crossing (\d+) with (\S+) crossing (\d+), turn (\d), mirrored (\w+); (\d+) crossings drawn", line)
        if not m:
            continue
        g, n1, c1, n2, c2, turn, mir, nc = m.groups()
        if n1 not in table or n2 not in table:
            continue
        pd = ast.literal_eval(lines[k + 1].strip()[3:])
        examples.append((n1, int(c1), n2, int(c2), mir == "True", pd, int(g)))
    done = 0
    out_rows = []
    used, shown = {}, {}
    for n1, c1, n2, c2, mir, pd, g in examples:
        if done >= 4:
            break
        pieces = []
        for name, c, mirrored in ((n1, c1, False), (n2, c2, mir)):
            code = code_of_signature(table[name])
            link = regina_from_code(code)
            if mirrored:
                link = mirror_of(link)
            eps = link.crossing(c).sign()
            ell = linking_after_oriented_smoothing(link, c)
            unknot = is_unknot(opened_against_orientation(link, c))
            # The number printed in the paper is the one in Regina's order, not ours.
            own = link_of_signature(table[name])
            numbers = {m[c] for m in same_crossings(regina_from_code(code, only=[c]), own)}
            printed = min(numbers)
            # The PD code that Regina writes lists the crossings in another order.
            in_pd = {m[printed] for m in same_crossings(own, regina.Link.fromPD(own.pdData()))}
            check(f"  crossing {printed} of {name} is entry {sorted(in_pd)} of the PD code that Regina writes", len(in_pd) == 1)
            own = mirror_of(own) if mirrored else own
            unknot = unknot and is_unknot(opened_against_orientation(own, printed))
            check(f"  crossing {c} of {name} in our order is crossing {sorted(numbers)} as numbered by Regina 7.4, "
                  f"with the same sign and linking number", own.crossing(printed).sign() == eps
                  and linking_after_oriented_smoothing(own, printed) == ell)
            if name == "15nh_010865":
                MACROS["crossingEll"] = printed
            used[name] = table[name]
            shown[(name, c)] = f"{printed} [{min(in_pd)}]"
            w = T ** (-3 * ell) * jones(link)
            pieces.append((name, c, eps, ell, unknot, w))
        glued = regina.Link.fromPD(pd)
        vg = jones(glued)
        (na, ca, e1, l1, u1, w1), (nb, cb, e2, l2, u2, w2) = pieces
        lhs = (1 + T + T ** 2) * (vg - 1)
        rhs = -T ** (1 - (e1 + e2) // 2) * (w1 - 1) * (w2 - 1)
        ok = u1 and u2 and lhs == rhs and len(pd) == len(code_of_signature(table[n1])) + len(code_of_signature(table[n2])) - 2
        check(f"gluing rule for V, exact form, on {n1} crossing {c1} with {n2} crossing {c2}{' (mirrored)' if mir else ''}: "
              f"opening gives the unknot ({u1}, {u2}); signs {e1}, {e2}; linking numbers {l1}, {l2}; "
              f"(1+t+t^2)(V(G)-1) = -t^(1-(e1+e2)/2)(W1-1)(W2-1)", ok, f"G has {len(pd)} crossings, V(G) = 1 modulo {modulus(vg)}")
        out_rows.append(f"{tt(n1)}, {shown[(n1, c1)]} & {tt(nb)}, {shown[(nb, cb)]}{' (mirror)' if mir else ''} & ${e1}$, ${e2}$ & ${l1}$, ${l2}$ & {len(pd)} & {modulus(vg)} \\\\")
        done += 1
    check("the exact gluing rule for V was tested on at least three glued knots", done >= 3)
    BLOCKS["table_rule_j"] = "\n".join(out_rows)
    if "sigs_rule_j" not in NOT_COMPUTED:
        BLOCKS["sigs_rule_j"] = verbatim([f"{name}  {sig}" for name, sig in used.items()])


def check_rule_h():
    """(P(T)-1)(P(G)-1) = (P(K1)-1)(P(K2)-1) for the gluing of homfly_glue.py."""
    sys.path.insert(0, str(WORK / "knot-tables"))
    import homfly_glue
    sigs = {"15nh_019788": "pabcdefbghijkgalhkcfmnjiomednolRYSutbyg+5",
            "14nh_08463": "oabcdefghijfkledcjmhangmiblknx1uvcdmW2j",
            "17nh_2646527": "rabcdecfghijaklmhgndeloipbkqjpfnmoqxtkzwddV681n",
            "15nh_107268": None}
    for name, sig, *_ in csv.reader(open(RECORDED)) if RECORDED.exists() else ():
        if name == "15nh_107268":
            sigs[name] = sig
    trefoil = {+1: homfly(regina.Link.fromPD(braid_pd([1, 1, 1], 2)[0])),
               -1: homfly(regina.Link.fromPD(braid_pd([-1, -1, -1], 2)[0]))}
    rows = []
    tested = 0
    for n1, n2 in (("15nh_019788", "15nh_107268"), ("15nh_019788", "15nh_019788"), ("17nh_2646527", "14nh_08463"),
                   ("15nh_107268", "15nh_107268")):
        if sigs[n1] is None or sigs[n2] is None:
            skip(f"the gluing rule for P on {n1} and {n2}", "knot-tables/homfly/recorded.csv")
            continue
        k1 = homfly_glue.code_of(regina.Link.fromKnotSig(sigs[n1]))
        k2 = homfly_glue.code_of(regina.Link.fromKnotSig(sigs[n2]))
        u1 = homfly_glue.unknotting_crossings(k1)[0]
        u2 = homfly_glue.unknotting_crossings(k2)[0]
        l1 = regina_from_code(k1)
        e1 = l1.crossing(u1).sign()
        l2 = regina_from_code(k2)
        e2 = l2.crossing(u2).sign()
        mirrored = e1 != e2
        k2m = homfly_glue.mirror(k2, 2 * len(k2)) if mirrored else k2
        found = None
        for exch in (False, True):
            g = homfly_glue.renumbered(homfly_glue.glued(k1, u1, k2m, u2, exch))
            if g is None:
                continue
            lg = regina.Link.fromPD(g)
            pg = homfly(lg)
            p1 = homfly(regina_from_code(k1))
            p2 = homfly(regina.Link.fromPD([list(c) for c in k2m]))
            if (trefoil[e1] - 1) * (pg - 1) == (p1 - 1) * (p2 - 1):
                found = (exch, len(g), modulus(pg), modulus(jones_of_homfly(pg)))
        ok = found is not None and is_unknot(changed(regina_from_code(k1), [u1])) and is_unknot(changed(regina_from_code(k2), [u2]))
        check(f"gluing rule for P on {n1} crossing {u1} (sign {e1}) and {n2} crossing {u2}{' mirrored' if mirrored else ''}: "
              f"(P(T)-1)(P(G)-1) = (P(K1)-1)(P(K2)-1) for one of the two crossings put back", ok, str(found))
        if found:
            tested += 1
            rows.append(f"{tt(n1)} & {tt(n2)}{' (mirror)' if mirrored else ''} & ${e1}$ & {found[1]} & {found[2]} & {found[3]} \\\\")
    if sigs["15nh_107268"] is None:
        NOT_COMPUTED.append("table_rule_h")
        check("the gluing rule for P was tested on the two glued knots whose signatures are in this script", tested == 2)
        return
    BLOCKS["table_rule_h"] = "\n".join(rows)
    check("the gluing rule for P was tested on at least three glued knots", tested >= 3)


def check_m_and_pieces(phi):
    """The middle knot M of Section 6 and the braid pieces."""
    rec = json.loads((WORK / "knot-tables/twist/pieces/adjacent3_borromean.json").read_text())
    code = [list(c) for c in rec["pd_code"]]
    marked = list(rec["crossings_to_exchange"])
    m = regina_from_code(code)
    all_unknots = all(is_unknot(changed(m, subset)) for r in (1, 2, 3) for subset in itertools.combinations(marked, r))
    check(f"M ({len(code)} crossings): changing any non-empty set of the crossings {marked} gives the unknot", all_unknots)
    pm, vm = homfly(m), jones(m)
    signs = [m.crossing(c).sign() for c in marked]
    check("V(M) is not 1 and P(M) is not 1", vm != 1 and pm != 1, f"signs of the marked crossings {signs}")
    alex = pm.subs(a=1)
    check("P(M) at a = 1 is 1, so M and every knot glued through it has Alexander-Conway polynomial 1", alex == 1)
    small = regina.Link(m)
    small.simplifyToLocalMinimum()  # deterministic, unlike intelligentSimplify
    MACROS["crossingsM"] = len(code)
    BLOCKS["pd_M"] = verbatim([" ".join(str(tuple(c)).replace(" ", "") for c in code[k:k + 6]) for k in range(0, len(code), 6)]
                              + [f"marked crossings (counted from 0): {marked}"])
    MACROS["crossingsMsimplified"] = small.size()
    rows = []
    braid_lines = []
    B4 = BraidGroup(4)
    for mod in (2, 3, 4, 5):
        rec = json.loads((WORK / f"data/pieces/piece_mod{mod}.json").read_text())
        word = rec["braid_word"]
        word = list(map(int, json.loads(word) if isinstance(word, str) else word))
        link = link_of_braid(word)
        v = jones(link)
        u = int(rec["unknotting_crossing"])
        pdp = build_twisted.planar_diagram_code([tuple(c) for c in rec["pd_code"]])
        lp = regina_from_code(pdp, only=[u])
        unk = is_unknot(changed(lp, [u]))
        same = jones(lp) == v
        vec = hecke_word(word)
        hecke_ok = same_mod(vec, hecke_word([-1, 2, 3]), mod)
        k = (len(word) - 5) // 2
        inv = lambda w: [-l for l in reversed(w)]
        check(f"braid piece for {mod} has the form a s1^-2 a^-1 s1 s2 s3",
              word == word[:k] + [-1, -1] + inv(word[:k]) + [1, 2, 3])
        check(f"braid piece for {mod} ({len(word)} crossings): Jones 1 modulo {mod} and not 1; PD file is the same knot "
              f"by V; changing crossing {u} gives the unknot; braid equals g_1^-1 g_2 g_3 in the Hecke algebra modulo {mod}, "
              f"so P = 1 modulo {mod}",
              modulus(v) % mod == 0 and v != 1 and unk and same and hecke_ok, f"largest modulus of V: {modulus(v)}")
        a = word[:k]
        check(f"the braid a_{mod} ({len(a)} letters) is 1 in the Hecke algebra modulo {mod}, but not 1 in B_4",
              same_mod(hecke_word(a), hecke_word([]), mod) and B4(a) != B4([]))
        if mod in MQ_BRAIDS:
            printed = mq_word(mod)
            check(f"a_{mod} equals in B_4 the braid of Maria and Queffelec for {mod} ({len(printed)} letters as printed)",
                  B4(a) == B4(printed), "letter by letter the same" if a == printed else "a different word")
            check(f"  the printed braid is 1 in the Hecke algebra modulo {mod}",
                  same_mod(hecke_word(printed), hecke_word([]), mod))
            if mod == 2:
                MACROS["lettersATwo"], MACROS["lettersMQTwo"] = len(a), len(printed)
            else:
                check(f"  a_{mod} is the printed word letter by letter", a == printed)
        braid_lines += [f"a_{mod} ({len(a)} letters):"] + word_lines(a)
        rows.append(f"{mod} & {len(a)} & {len(word)} & {modulus(v)} \\\\")
    BLOCKS["table_pieces"] = "\n".join(rows)
    BLOCKS["braids_a"] = verbatim(braid_lines)


def base_knots():
    """For every modulus in the recorded census, the smallest knot with Jones polynomial 1
    modulo it, plus our 23-crossing knot for 6. Used for the connected-sum comparison."""
    if not RECORDED.exists():
        return None
    best = {}
    for name, sig, gj, gh in csv.reader(open(RECORDED)):
        n, g = int(name[:2]), int(gj)
        if g > 1 and (g not in best or n < best[g][0]):
            best[g] = (n, name, sig)
    best[6] = (23, "six", "xabcdefgedchijklamnkofgpqbrstijnlqpohuvtswuvwrmxvZKAAzb--9o-Zmm")
    out = {}
    for g, (n, name, sig) in best.items():
        link = link_of_signature(sig)
        out[g] = (link.size(), jones(link), name)
    return out


def sum_bound(target, bases, limit=40):
    """Fewest crossings of a connected sum of copies of one base knot whose Jones polynomial
    (the product of the factors) is 1 modulo target. Returns (crossings, base, copies)."""
    best = None
    for g, (n, v, name) in bases.items():
        p = RT(1)
        for c in range(1, limit + 1):
            p = p * v
            if modulus(p) % target == 0 and modulus(p) != 0:
                if best is None or c * n < best[0]:
                    best = (c * n, name, c)
                break
    return best


def comparison_table(rows, bases):
    if not all(path.exists() for path in (RECORDED, TANGLES, CHAINS)):
        skip("the table that compares the glued knots with sums of copies of one knot (code/version-f/checks.py computes the table of the merged paper)",
             "the list of knots of the census that this table uses")
        NOT_COMPUTED.extend(["table_compare", "compare_key", "compare_summary"])
        return
    lines = []
    smaller_sum, smaller_glued, no_sum = [], [], []
    signatures = {}
    for path, column in (("knot-tables/twist/tangles_recorded.csv", 1), ("knot-tables/twist/chain_candidates.csv", 1),
                         ("knot-tables/homfly/recorded.csv", 1)):
        for row in csv.reader(open(WORK / path)):
            signatures.setdefault(row[0], row[column])
    short = {"M": "$M$", "piece_mod5": "$Q_5$", "piece4_24_from_18nh_14071042": "$Q_4'$",
             "piece4_25_from_19nh_050679993": "$Q_4''$"}
    parts_of = {}
    for g in rows:
        title = min(rows[g])[2]
        parts_of[g] = (re.findall(r"(\d\dnh_\d+) crossing", title) if title.startswith("FOUND")
                       else title.split(":")[0].split()[1:])
    census = sorted({x for g in rows if g > 5 for x in parts_of[g] if x not in short})
    letters = {x: chr(ord("a") + k) for k, x in enumerate(census)}
    for g in sorted(rows):
        if g in (0, 1, 2, 3, 4, 5):
            continue
        drawn, simp, title, path = min(rows[g])
        b = sum_bound(g, bases)
        sb = (f"{b[0]} ({b[2]} cop{'y' if b[2] == 1 else 'ies'})") if b else "none"
        pieces = ", ".join(short[x] if x in short else f"\\textsf{{{letters[x]}}}" for x in parts_of[g])
        if title.startswith("FOUND"):
            pieces += " (Thm.~\\ref{thm:gluingV})"
        elif title.startswith("TREE"):
            pieces = "$M$; " + pieces
        lines.append(f"{g} & {drawn} & {simp} & {sb} & {pieces} \\\\")
        (smaller_sum if b and b[0] < simp else smaller_glued if b else no_sum).append(g)
    BLOCKS["table_compare"] = "\n".join(lines)
    key = [f"{letters[x]}  {x}  {signatures[x]}" for x in census]
    for x, label in (("piece4_24_from_18nh_14071042", "Q_4'  from 18nh_14071042"),
                     ("piece4_25_from_19nh_050679993", "Q_4'' from 19nh_050679993")):
        link = link_of_signature(signatures[x])
        v = jones(link)
        # The Jones polynomial rules out most crossings quickly; the true unknot test is slow on knots.
        unknotting = any(jones(changed(link, [i])) == 1 and is_unknot(changed(link, [i])) for i in range(link.size()))
        check(f"{x} ({link.size()} crossings) has Jones polynomial 1 modulo 4, not 1, and an unknotting crossing",
              modulus(v) % 4 == 0 and v != 1 and unknotting)
        key += [label, "   " + signatures[x]]
    BLOCKS["compare_key"] = verbatim(key)
    say = lambda xs: ", ".join(f"${x}$" for x in xs[:-1]) + f" and ${xs[-1]}$" if len(xs) > 1 else f"${xs[0]}$"
    BLOCKS["compare_summary"] = (f"The column with one copy, for $6$, is the knot of Table~\\ref{{tab:six}}. The connected sum "
                                 f"(or that knot) has fewer crossings for the moduli {say(smaller_sum)}; the glued knot has fewer for "
                                 f"{say(smaller_glued)}; and for {say(no_sum)} sums of copies of one knot give nothing.")


# ---------------------------------------------------------------- generated blocks

def render_macros():
    return "\n".join(f"\\newcommand{{\\{k}}}{{{v}}}" for k, v in sorted(MACROS.items()))


def apply_blocks(write):
    BLOCKS["macros"] = render_macros()
    text = PAPER.read_text()
    new = text
    for name, body in BLOCKS.items():
        pat = re.compile(rf"(%BEGIN GENERATED {name}\n)(.*?)(%END GENERATED {name})", re.S)
        if not pat.search(new):
            check(f"paper.tex has a generated block named {name}", False)
            continue
        new = pat.sub(lambda m: m.group(1) + body + "\n" + m.group(3), new)
    if write:
        PAPER.write_text(new)
        print("paper.tex blocks written")
    else:
        if NOT_COMPUTED:
            skip(f"the generated blocks {', '.join(NOT_COMPUTED)} and the number homflyFiveCount are what this script computes",
                 "a list from the census")
        check(f"every generated block in paper.tex {'that was computed ' if NOT_COMPUTED else ''}is exactly what this script computes", new == text)


def main():
    global BRACKET_SIGN
    write = "--write" in sys.argv
    BRACKET_SIGN = bracket_sign()
    check_conventions()
    check_hecke_and_reps()
    braids = check_gwy()
    phi = phi_basis()
    check("Phi(g_e) = delta^3 and Phi(g_{s1 s2 s3}) = a^-3 (closure is the unknot)",
          phi[tuple(range(4))] == DELTA ** 3 and phi[[w for w, x in REDUCED.items() if x == [1, 2, 3]][0]] == A ** -3)
    check_171(phi, braids)
    check_small_homfly()
    check_six()
    check_rule_j()
    check_rule_h()
    check_m_and_pieces(phi)
    bases = base_knots()
    rows = check_glued(bases)
    comparison_table(rows, bases)
    apply_blocks(write)
    print(f"finished in {time.time() - START:.0f} s; {len(FAILURES)} failures", flush=True)
    for f in FAILURES:
        print("  FAILED:", f)
    sys.exit(1 if FAILURES else 0)


if __name__ == "__main__":
    main()
