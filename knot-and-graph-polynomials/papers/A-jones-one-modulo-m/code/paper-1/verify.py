# Paper A uses this for an earlier script that verify.py runs; it checks the census results, the 17-crossing knot and the single powers. How to run it: see README.md of the paper folder.
"""Recompute every explicit claim of paper.tex, and check that paper.tex prints the result.

Run from the project folder, with SageMath in Docker:

    docker run --rm --cpus=2 -v "$PWD":/project:ro sagemath/sagemath:latest \
        "sage -python /project/paper-1/verify.py"

Every knot code, polynomial and table in paper.tex stands between two comment lines
"% BEGIN GENERATED name" and "% END GENERATED name". This script makes the text of each such
block again from the project's data files and compares it with what paper.tex holds. With the
option --write (and the folder paper-1 mounted so that it can be written) it fills the blocks.

Jones polynomials are computed by Regina and by the function own_jones below, which shares no
code with Regina. For the six knots whose planar diagram codes are printed, SageMath computes
the polynomial a third time. The census itself is not run again: the counts are read from the
output files of the census runs.
"""
import csv
import gzip
import math
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "knot-tables", "pylib"))
import regina
from sage.all import Knot, LaurentPolynomialRing, PolynomialRing, ZZ, factor

R = LaurentPolynomialRing(ZZ, "t")
t = R.gen()
P = PolynomialRing(ZZ, "t")
f = (1 - t) * (1 - t**3) * (1 + t**2) * (1 - t + t**2)
s = 1 - t + t**2
failures = []


def check(text, ok):
    print(("ok      " if ok else "FAILED  ") + text, flush=True)
    if not ok:
        failures.append(text)


def path(*parts):
    return os.path.join(ROOT, *parts)


def skip(text, table):
    """Report checks that are left out because a table made by other people is not included."""
    print(f"SKIPPED {text}: {table} is not included (see README.md of the paper folder)", flush=True)


# ---------------------------------------------------------------- Jones polynomials

def poly_add(target, source, shift, factor_):
    for e, c in source.items():
        target[e + shift] = target.get(e + shift, 0) + factor_ * c


def own_jones(pd):
    """Jones polynomial of a planar diagram code, by the Kauffman bracket.

    The crossings are added one at a time. A state is a way of joining the loose ends; for
    each state the polynomial in A is kept as a dictionary exponent -> coefficient.
    """
    def join(matching, loops, x, y):
        if x == y and x not in matching:
            return loops + 1
        if matching.get(x) == y:
            del matching[x], matching[y]
            return loops + 1
        end_x = matching.pop(x) if x in matching else x
        end_y = matching.pop(y) if y in matching else y
        matching[end_x], matching[end_y] = end_y, end_x
        return loops

    left = [tuple(c) for c in pd]
    states, seen = {(): {0: 1}}, set()
    while left:
        crossing = max(left, key=lambda c: sum(e in seen for e in c))
        left.remove(crossing)
        seen.update(crossing)
        a, b, c, d = crossing
        new = {}
        for key, poly in states.items():
            for power, pairs in ((1, ((a, b), (c, d))), (-1, ((a, d), (b, c)))):
                matching, loops = dict(key), 0
                for x, y in pairs:
                    loops = join(matching, loops, x, y)
                value = {e + power: k for e, k in poly.items()}
                for _ in range(loops):          # each closed loop is a factor -A^2 - A^-2
                    bigger = {}
                    poly_add(bigger, value, 2, -1)
                    poly_add(bigger, value, -2, -1)
                    value = bigger
                slot = new.setdefault(tuple(sorted(matching.items())), {})
                poly_add(slot, value, 0, 1)
        states = new
    assert list(states) == [()]
    A = LaurentPolynomialRing(ZZ, "A").gen()
    total = sum(k * A**e for e, k in states[()].items())
    bracket, rest = (total).quo_rem(-A**2 - A**-2)
    assert rest == 0
    writhe = 0
    for a, b, c, d in pd:                       # over strand from d to b, or from b to d
        writhe += 1 if (b - d == 1 or d - b > 1) else -1
    value = (-A**3) ** (-writhe) * bracket
    result = R(0)
    for e, k in value.dict().items():
        e = int(e)
        assert e % 4 == 0
        result += k * t ** (-e // 4)
    return result


def regina_jones(link):
    poly = link.jones()
    result = R(0)
    for e in range(poly.minExp(), poly.maxExp() + 1):
        c = int(str(poly[e]))
        if c:
            assert e % 2 == 0
            result += c * t ** (e // 2)
    return result


def mirror(V):
    return V.subs({t: t**-1})


def ends(V):
    exps = [int(e) for e in V.dict()]
    return min(exps), max(exps)


def normal(V):
    """V or its mirror image, whichever has the larger sum of lowest and highest power."""
    low, high = ends(V)
    if low + high > 0:
        return V
    if low + high < 0:
        return mirror(V)
    return max(V, mirror(V), key=lambda W: [int(W[e]) for e in range(low, high + 1)])


def content(V):
    return math.gcd(*[int(c) for c in (V - 1).dict().values()])


def determinant(V):
    return abs(sum(int(c) * (-1) ** (int(e) % 2) for e, c in V.dict().items()))


def link_of(signature):
    return regina.Link.fromKnotSig(signature)


def pd_of(link):
    return [[int(x) for x in crossing] for crossing in link.pdData()]


def homfly(link):
    """HOMFLY-PT polynomial as text, the same for a knot and its mirror image."""
    other = regina.Link(link)
    other.reflect()
    return min(link.homfly().str(), other.homfly().str())


def homfly_is_one_modulo(link, m):
    terms = {}
    pattern = r"([+-]?)\s*(\d*)\s*((?:[xy](?:\^-?\d+)?\s*)*)"
    for sign, number, rest in re.findall(pattern, str(link.homflyAZ())):
        if not number and not rest.strip():
            continue
        value = int(number) if number else 1
        terms[rest.strip()] = terms.get(rest.strip(), 0) + (-value if sign == "-" else value)
    terms[""] = terms.get("", 0) - 1
    return all(v % m == 0 for v in terms.values())


def volume(link):
    """Volume from the SnapPea kernel inside Regina: a numerical answer, not a proof."""
    for attempt in range(40):
        space = regina.SnapPeaTriangulation(link.complement())
        if attempt:
            space.randomise()
        if space.solutionType() == regina.SnapPeaTriangulation.Solution.Geometric:
            return space.volume()
    return None


# ---------------------------------------------------------------- LaTeX text

def tex_number(n):
    return f"{n:,}".replace(",", "{,}")


def tex_poly(V):
    text = ""
    for e in sorted(int(e) for e in V.dict()):
        c = int(V[e])
        size = abs(c)
        power = "" if e == 0 else "t" if e == 1 else "t^{%d}" % e
        term = power if (size == 1 and power) else f"{size}{power}"
        text += ("-" if c < 0 else "+" if text else "") + term
    return text


def wrapped_poly(V, per_line=9):
    pieces = re.findall(r"[+-]?[^+-]*(?:\^\{-?\d+\})?", tex_poly(V))
    pieces = [p for p in pieces if p]
    lines = ["".join(pieces[i:i + per_line]) for i in range(0, len(pieces), per_line)]
    return "\\\\\n&\\quad ".join(lines)


def factored(V, m):
    """V written as 1 + (sign) m t^k f(t) * (product of further factors)."""
    W = R({int(e): int(c) // m for e, c in (V - 1).dict().items()})
    assert m * W == V - 1
    Q, rest = W.quo_rem(f)
    if rest != 0:
        return None
    low, _ = ends(Q)
    Q0 = P((Q * t**-low).dict())
    sign, text, product = 1, "", R(1)
    groups = []
    for g, k in factor(Q0):
        if g[0] < 0:
            g, sign = -g, sign * (-1) ** k
        groups.append((g, k))
    sign *= int(factor(Q0).unit())
    names = {P([1, -1, 1]): "s", P([1, -1]): "(1-t)"}
    groups.sort(key=lambda g: (0 if g[0] == P([1, -1, 1]) else 1 if g[0] == P([1, -1]) else 2))
    for g, k in groups:
        name = names.get(g) or "(" + tex_poly(R(g.dict())) + ")"
        text += "\\," + name + ("^{%d}" % k if k > 1 else "")
        product *= R(g.dict()) ** k
    assert V == 1 + sign * m * t**low * f * product
    power = "" if low == 0 else "t" if low == 1 else "t^{%d}" % low
    return "1" + ("+" if sign > 0 else "-") + f"{m}{power}\\,f" + text


def pd_text(pd, width=70):
    items = ["[" + ",".join(map(str, c)) + "]" for c in pd]
    lines, line = [], "["
    for i, item in enumerate(items):
        item += "," if i + 1 < len(items) else "]"
        if len(line) + len(item) > width:
            lines.append(line)
            line = " "
        line += item
    return "\n".join(lines + [line])


# ---------------------------------------------------------------- data files

def census_rows():
    for name in ("rust_upto16", "rust_17n-hyp", "rust_17n-satellite", "rust_18n-hyp",
                 "rust_18n-satellite", "rust_19n-hyp", "rust_19n-satellite"):
        for line in open(path("knot-tables", "moduli", name + ".csv")):
            head, coefficients = line.rstrip("\n").split("|")
            name_, signature, kind, g, power, low = head.split(",")
            yield name_, signature, kind, int(g), int(power), int(low), coefficients


blocks = {}
start = time.time()
# The census and the lists made from it are the work of B. Burton and are not included. Without them the signatures of the
# four knots for 5, and the codes of two more knots, are taken from the text of the paper, and the other checks are skipped.
CENSUS = "the extract of Burton's census in knot-tables/moduli"
have_census = all(os.path.exists(path("knot-tables", "moduli", name)) for name in (
    "rust_upto16.csv", "rust_17n-hyp.csv", "rust_18n-hyp.csv", "rust_19n-hyp.csv", "upto16.csv", "python_partial_17_18.csv"))
BEYOND = [("knot-tables", "twist", "all-lengths", "new_knots_registry.csv"), ("found", "small-knots", "twisted-A-triples.txt"),
          ("found", "small-knots", "mod5-twisted-search-C.txt"), ("check-outputs", "all_tangles_classified_final.txt")]
have_beyond = all(os.path.exists(path(*parts)) for parts in BEYOND)
taken_from_text = set()
printed = open(os.path.join(HERE, "paper.tex")).read()


def printed_block(name):
    return re.search(r"% BEGIN GENERATED " + re.escape(name) + r"\n(.*?)% END GENERATED", printed, re.S).group(1)


if have_census:
    census = list(census_rows())
    signature_of = {row[0]: row[1] for row in census}
else:
    census = []
    signature_of = dict(re.findall(r"^(\d\dnh_\d+) +(\S+)$", printed_block("four signatures"), re.M))
    taken_from_text |= {"four signatures", "counts", "pd 16nh_0186985", "pd 18nh_00594480"}
file_poly = {row[0]: sum(int(c) * t ** (row[5] + i) for i, c in enumerate(row[6].split()))
             for row in census if row[3] >= 3 or row[0] in ("12nh_229", "12nh_509", "18nh_00594480")}

print("--- test of own_jones on the two trefoils")
check("own_jones on the left-handed trefoil", own_jones([[1, 4, 2, 5], [3, 6, 4, 1], [5, 2, 6, 3]]) == t**-1 + t**-3 - t**-4)
check("own_jones on the right-handed trefoil", own_jones([[1, 5, 2, 4], [3, 1, 4, 6], [5, 3, 6, 2]]) == t + t**3 - t**4)

if have_census:
    print("--- the table of counts")
    counts = {}
    for name, _, kind, g, *_ in census:
        if kind == "one":
            key = (int(name[:2]), g)
            counts[key] = counts.get(key, 0) + 1
    values = sorted({g for _, g in counts})
    check(f"values of g that occur: {values}", values == [2, 3, 4, 5])
    check("no knot with g > 1 below 12 crossings", min(c for c, _ in counts) == 12)
    rows = []
    for c in range(12, 20):
        entries = [counts.get((c, g), 0) for g in (2, 3, 4, 5)]
        print("   ", c, entries)
        rows.append(f"{c} & " + " & ".join(tex_number(n) for n in entries) + " & 0\\\\")
    blocks["counts"] = "\n".join(rows)
    draft = open(path("results-draft.md")).read()
    for c in range(12, 20):
        line = "| %d | " % c + " | ".join(f"{counts.get((c, g), 0):,}" for g in (2, 3, 4, 5)) + " | 0 |"
        check(f"row {c} is the row of results-draft.md", line in draft)
    check("the four knots with g = 5", sorted(r[0] for r in census if r[2] == "one" and r[3] == 5)
          == ["17nh_1956596", "19nh_026709103", "19nh_089725130", "19nh_093843735"])
    second = {}
    for name in ("upto16.csv", "python_partial_17_18.csv"):
        for row in csv.reader(open(path("knot-tables", "moduli", name))):
            if row[2] == "one" and int(row[0][:2]) <= 17:
                key = (int(row[0][:2]), int(row[3]))
                second[key] = second.get(key, 0) + 1
    check("Regina's own lists give the same counts up to 17 crossings",
          second == {k: v for k, v in counts.items() if k[0] <= 17})
    eliahou_fromentin = {2: [4, 9, 35, 140, 582], 3: [1, 0, 1, 2, 26], 4: [0, 0, 0, 1, 0], 5: [0] * 5}
    different = [(m, 12 + i) for m, row in eliahou_fromentin.items() for i, n in enumerate(row)
                 if n != sum(counts.get((12 + i, g), 0) for g in values if g % m == 0)]
    check(f"cells that differ from the table of Eliahou and Fromentin: {different}", different == [(4, 16)])
    check("one knot with g = 4 at 16 crossings: 16nh_0186985",
          [r[0] for r in census if r[2] == "one" and r[3] == 4 and r[0][:2] == "16"] == ["16nh_0186985"])
else:
    skip("the table of counts of the census and its comparison with Regina's lists and with Eliahou and Fromentin", CENSUS)
log = open(path("knot-tables", "moduli", "rust_17to19.log")).read()
if os.path.exists(path("knot-tables", "scan_mod5_17to19.log")):
    log5 = open(path("knot-tables", "scan_mod5_17to19.log")).read()
    for n in (29, 86, 245, 6283385, 39866095, 253510828):
        check(f"both programs read a table of {n} knots", f"done: {n} knots read" in log and f": {n} knots in" in log5)
else:
    skip("both programs read the same numbers of knots with 17 to 19 crossings", "knot-tables/scan_mod5_17to19.log")
check("Regina read 1701935 knots up to 16 crossings with no hit modulo 5",
      "done: 1701935 knots, 0 hits modulo 5" in open(path("knot-tables", "scan_mod5_upto16.log")).read())

if have_census:
    print("--- single powers of t in the tables")
    powers = {}
    for name, _, kind, g, power, *_ in census:
        if kind != "one":
            for m in range(2, g + 1):
                if g % m == 0:
                    powers.setdefault((m, abs(power)), []).append(name)
    print("   ", {k: len(v) for k, v in powers.items()})
    check("nontrivial single powers: only t^12 modulo 2 and t^18 modulo 3 (up to mirror image)",
          set(powers) == {(2, 12), (3, 18)})
    eighteen = [n[:2] for n in powers[(3, 18)]]
    check("t^18 modulo 3: 18 knots with 18 crossings and 48 with 19",
          (eighteen.count("18"), eighteen.count("19"), len(eighteen)) == (18, 48, 66))
else:
    skip("the knots of the census whose Jones polynomial is a single power of t modulo m", CENSUS)

print("--- the six knots whose codes are printed")


def printed_knot(name, expected_pd=None):
    if name in signature_of:
        link = link_of(signature_of[name])
    else:                                            # without the census: from the code that the paper prints
        link = regina.Link.fromPD([list(map(int, x)) for x in re.findall(r"\[(\d+), *(\d+), *(\d+), *(\d+)\]", printed_block("pd " + name))])
    pd = pd_of(link)
    V = regina_jones(link)
    check(f"{name}: {link.size()} crossings, one component",
          link.size() == int(name[:2]) and link.countComponents() == 1)
    check(f"{name}: own_jones agrees with Regina", own_jones(pd) == V)
    W = R(Knot(pd).jones_polynomial())
    check(f"{name}: SageMath agrees with Regina", W in (V, mirror(V)))
    if have_census:
        check(f"{name}: agrees with the census output", file_poly[name] in (V, mirror(V)))
    else:
        skip(f"{name}: agrees with the census output", CENSUS)
    if expected_pd:
        check(f"{name}: PD code is the one in found/small-knots", expected_pd == pd)
    blocks["pd " + name] = pd_text(pd)
    return link, pd, V


four = {}
wanted = {"17nh_1956596": 1 - 5 * t * f * s, "19nh_026709103": 1 - 5 * f * s,
          "19nh_089725130": 1 - 5 * t**-2 * f * s * (1 - t),
          "19nh_093843735": 1 + 5 * t**-4 * f * s * (1 - t)}
rows = []
for name in wanted:
    text = open(path("found", "small-knots", name + ".txt")).read()
    link, pd, V = printed_knot(name, eval(re.search(r"PD code: (\[\[.*\]\])", text).group(1)))
    four[name] = (link, pd, V)
    check(f"{name}: V has the factored form", V == wanted[name])
    check(f"{name}: g = 5 and V is not 1", content(V) == 5 and V != 1)
    check(f"{name}: HOMFLY-PT polynomial is not 1 modulo 5", not homfly_is_one_modulo(link, 5))
    d = determinant(V)
    check(f"{name}: determinant {d} is +-1 modulo 120", d % 120 in (1, 119))
    check(f"{name}: determinant from SageMath's Alexander polynomial",
          abs(Knot(pd).alexander_polynomial()(-1)) == d)
    vol = volume(link)
    a2 = -int(sum(c * e * (e - 1) for e, c in V.dict().items())) // 6
    print("    volume", vol, "a2", a2, "span", ends(V))
    check(f"{name}: 10 divides a2 = {a2}", a2 % 10 == 0)
    tex_name = name.replace("_", "\\_")
    rows.append(f"\\texttt{{{tex_name}}} & ${factored(V, 5)}$ & {d} & {a2} & {vol:.4f}\\\\")
blocks["four knots"] = "\n".join(rows)
blocks["four signatures"] = "\n".join(f"{n:15s} {signature_of[n]}" for n in wanted)

link, pd, V = four["17nh_1956596"]
blocks["poly 17nh_1956596"] = wrapped_poly(V, 8)
K = Knot(pd)
alexander = K.alexander_polynomial()
alexander = R(alexander.dict())
low, high = ends(alexander)
alexander *= t ** (-(low + high) // 2)
alexander *= 1 if sum(alexander.dict().values()) == 1 else -1
blocks["alexander 17nh_1956596"] = tex_poly(alexander)
text = open(path("found", "small-knots", "17nh_1956596.txt")).read()
dt = re.search(r"DT code: (\[.*\])", text).group(1)
VK = R(Knot(eval(re.search(r"PD code: (\[\[.*\]\])", text).group(1))).jones_polynomial())
from sage.all import Knots
W = R(Knots().from_dowker_code(eval(dt)).jones_polynomial())
check("17nh_1956596: the Dowker-Thistlethwaite code gives the same polynomial", W in (V, mirror(V)))
blocks["dt 17nh_1956596"] = "$" + dt + "$"


def lean_pairing(name):
    text = open(path("lean-library", "our-work", "OurWork", "Certificates", name + ".lean")).read()
    return eval(re.search(r"def arcs : List \(ℕ × ℕ\) :=\s*(\[.*?\])\n", text, re.S).group(1))


def pairing(pd):
    where = {}
    for c, crossing in enumerate(pd):
        for i, e in enumerate(crossing):
            where.setdefault(e, []).append((c, i))
    return [[d for d in where[e] if d != (c, i)][0] for c, crossing in enumerate(pd) for i, e in enumerate(crossing)]


def same_diagram(first, second):
    """Is there a renaming of the crossings that carries one gluing of darts to the other?

    A crossing may also be turned by half a turn (dart i becomes i + 2), which keeps the under
    strand under. Returns the renaming, or None. Orientation of the plane is kept.
    """
    n = len(first) // 4
    if len(second) != len(first):
        return None
    for target in range(n):
        for turn in (0, 2):
            image, todo, good = {0: (target, turn)}, [0], True
            while todo and good:
                c = todo.pop()
                for i in range(4):
                    d, j = first[4 * c + i]
                    c2, r = image[c]
                    d2, j2 = second[4 * c2 + (i + r) % 4]
                    r2 = (j2 - j) % 4
                    if d not in image and r2 in (0, 2):
                        image[d] = (d2, r2)
                        todo.append(d)
                    elif image.get(d) != (d2, r2):
                        good = False
                        break
            if good and len({c for c, _ in image.values()}) == n:
                return image
    return None


check("17nh_1956596: the printed code is the diagram of the Lean certificate, after renaming the crossings",
      same_diagram(pairing(pd), lean_pairing("Knot17nh1956596")) is not None)

link, pd, V = printed_knot("16nh_0186985")
V = normal(V)
check("16nh_0186985: g = 4", content(V) == 4)
print("    ", factored(V, 4), "determinant", determinant(V))
blocks["poly 16nh_0186985"] = wrapped_poly(V, 11)
if have_census:
    blocks["signature 16nh_0186985"] = signature_of["16nh_0186985"]

link, pd, V = printed_knot("18nh_00594480")
V = normal(V)
check("18nh_00594480: V is t^18 modulo 3", all(int(c) % 3 == 0 for c in (V - t**18).dict().values()))
check("18nh_00594480: Arf invariant 1, V(i) = -1 (V is -1 modulo 1 + t^2)",
      P((V * t**0).dict()) % P([1, 0, 1]) == -1)
check("18nh_00594480: determinant not divisible by 3", determinant(V) % 3 != 0)
print("    determinant", determinant(V), "volume", volume(link))
blocks["poly 18nh_00594480"] = wrapped_poly(V, 9)
if have_census:
    blocks["signature 18nh_00594480"] = signature_of["18nh_00594480"]
check("18nh_00594480: the printed code is the diagram of the Lean certificate, after renaming the crossings",
      same_diagram(pairing(pd), lean_pairing("Knot18nh00594480")) is not None)
square = V * V
check("the sum of two copies has V = t^36 modulo 3", all(int(c) % 3 == 0 for c in (square - t**36).dict().values()))

arcs = lean_pairing("Knot12n237")
label, pd12 = {}, []
for i in range(len(arcs)):
    dart = (i // 4, i % 4)
    label.setdefault(dart, len(label) // 2 + 1)
    label[tuple(arcs[i])] = label[dart]
# The labels follow the knot only after renumbering, so the polynomial comes from Regina's reading.
names, here, count = {}, (0, 0), 0
while count < 2 * (len(arcs) // 4):
    count += 1
    out = (here[0], (here[1] + 2) % 4)
    into = tuple(arcs[4 * out[0] + out[1]])
    names[out] = names[into] = count
    here = into
pd12 = [[names[(c, i)] for i in range(4)] for c in range(len(arcs) // 4)]
pd12 = [x if (x[2] - x[0]) in (1, 1 - len(arcs) // 2) else x[2:] + x[:2] for x in pd12]
V12 = normal(regina_jones(regina.Link.fromPD(pd12)))
check("12n237 (diagram of the Lean certificate): V is t^12 modulo 2",
      all(int(c) % 2 == 0 for c in (V12 - t**12).dict().values()))

print("--- the simplest shape 1 - m t f(t)")
if not have_census:
    skip("12nh_229, 12nh_509 and 15nh_015386 have V = 1 - m t f(t), and f divides V - 1 for all knots of the census with g = 3, 4, 5", CENSUS)
for name, m in (("12nh_229", 2), ("12nh_509", 3), ("15nh_015386", 4)) if have_census else ():
    V = regina_jones(link_of(signature_of[name]))
    check(f"{name}: V = 1 - {m} t f(t) up to mirror image", 1 - m * t * f in (V, mirror(V)))
check("f and s f written out", P(f.dict()) == P([1, -2, 3, -4, 4, -4, 3, -2, 1])
      and P((f * s).dict()) == P([1, -3, 6, -9, 11, -12, 11, -9, 6, -3, 1]))
for g in (3, 4, 5) if have_census else ():
    chosen = [row[0] for row in census if row[2] == "one" and row[3] == g]
    check(f"f divides V - 1 for all {len(chosen)} table knots with g = {g}",
          all((file_poly[n] - 1).quo_rem(f)[1] == 0 for n in chosen))
check("values used in the proofs: P(-1) = 8, f(-1) = 24, P''(1) = 12",
      P(f.dict())(-1) == 24 and P(((1 - t) * (1 - t**3) * (1 + t**2)).dict())(-1) == 8
      and P(((1 - t) * (1 - t**3) * (1 + t**2)).dict()).derivative(2)(1) == 12)

print("--- the knots beyond the tables")
knots = []
if have_beyond:
    beyond = []
    for line in open(path("knot-tables", "twist", "all-lengths", "new_knots_registry.csv")):
        part = line.split(",")
        beyond.append([part[2].split(":")[0], "1", part[5]])
    text = open(path("found", "small-knots", "twisted-A-triples.txt")).read()
    for seed, signature in re.findall(r"=== (\S+) twisted at.*?knot signature: (\S+)", text, re.S):
        if seed not in wanted:
            beyond.append([seed, "3", signature])
    text = open(path("found", "small-knots", "mod5-twisted-search-C.txt")).read()
    beyond.append([re.search(r"=== (\S+)", text).group(1), "4", re.search(r"knot signature: (\S+)", text).group(1)])
    text = open(path("check-outputs", "regina_only_new_knot_for_5_hosts_night.txt")).read()
    beyond.append([re.search(r"=== (\S+)", text).group(1), "3", re.search(r"knot signature (\S+)", text).group(1)])
    text = open(path("check-outputs", "all_tangles_classified_final.txt")).read()
    for signature, seed in re.findall(r"NOT KNOWN BEFORE.*?signature (\S+).*?from \d+ lines: ([^:]+):", text, re.S):
        beyond.append([seed, "T", signature])

    knots = []
    for seed, how, signature in beyond:
        link = link_of(signature)
        V = regina_jones(link)
        if content(V) == 6:
            print("    left out, a knot for 6:", seed)
            continue
        same = own_jones(pd_of(link)) == V
        V = normal(V)
        knots.append(dict(seed=seed, how=how, signature=signature, link=link, V=V, size=link.size(),
                          h=homfly(link), volume=volume(link), form=factored(V, 5)))
        check(f"{seed}, {how}: {link.size()} crossings, own_jones agrees, g = 5, HOMFLY-PT not 1 modulo 5, volume {knots[-1]['volume']}",
              same and content(V) == 5 and V != 1 and link.countComponents() == 1
              and not homfly_is_one_modulo(link, 5) and knots[-1]["volume"] is not None)
    check(f"number of knots: {len(knots)}", len(knots) == 27)
    known = {homfly(link) for link, _, _ in four.values()}
    check("the 27 HOMFLY-PT polynomials are different, up to mirror image, from each other and from those of the four table knots",
          len({k["h"] for k in knots} | known) == 31)
    check("f divides V - 1 for all 27", all(k["form"] for k in knots))
    check("determinants are +-1 modulo 120", all(determinant(k["V"]) % 120 in (1, 119) for k in knots))
    sizes = [k["size"] for k in knots]
    print("    crossings of the drawings:", {n: sizes.count(n) for n in sorted(set(sizes))})
    table = {normal(V): name for name, (_, _, V) in four.items()}
    groups = {}
    for k in knots:
        groups.setdefault(k["V"], []).append(k)
    print("    different Jones polynomials:", len(groups))
    print("    shared with a table knot:", {table[V]: len(g) for V, g in groups.items() if V in table})
    print("    shared among themselves only:", [len(g) for V, g in groups.items() if V not in table and len(g) > 1])
    knots.sort(key=lambda k: (0 if k["V"] in table else 1, -len(groups[k["V"]]), str(k["V"]), k["size"], k["volume"]))
    rows, signatures = [], []
    for number, k in enumerate(knots, 1):
        seed = k["seed"].replace("_", "\\_")
        rows.append(f"{number} & \\texttt{{{seed}}} & {k['how']} & {k['size']} & {k['volume']:.4f} & {determinant(k['V'])} & ${k['form']}$\\\\")
        signatures.append(f"{number:2d} {k['signature']}")
    blocks["beyond"] = "\n".join(rows)
    blocks["beyond signatures"] = "\n".join(signatures)
else:
    taken_from_text |= {"beyond", "beyond signatures"}
    skip("the 27 knots for 5 beyond the tables that this earlier draft lists (the script of the merged paper checks its own list of 89)",
         "the list of these knots with the names of the census")

# ---------------------------------------------------------------- comparison with paper.tex

if have_beyond:
    check("six drawings with 20 crossings, and 20 to 26 in all", sizes.count(20) == 6 and min(sizes) == 20 and max(sizes) == 26)
    check("Jones polynomials shared with table knots: 2, 3 and 1",
          {table[V]: len(g) for V, g in groups.items() if V in table}
          == {"17nh_1956596": 2, "19nh_093843735": 3, "19nh_089725130": 1})
    for how in ("1", "3", "4", "T"):
        print("    made in the way", how, ":", sum(k["how"] == how for k in knots))

print("--- numbers of searches, read from the last count in each log, and their place in paper.tex")
prose = open(os.path.join(HERE, "paper.tex")).read()
for name in ("A_triples_17to19", "B_quads_17to19", "C_quads3_upto16"):
    lines = re.findall(r"(\d+) seeds, (\d+) twisted knots", open(path("knot-tables", "twist", name + ".log")).read())
    for number in lines[-1]:
        check(f"{name}: {number} is printed in the paper", tex_number(int(number)) in prose)
for number in (1701935, 6283385, 39866095, 253510828, 352152252):
    check(f"{number} is printed in the paper", tex_number(number) in prose)
run = open(path("knot-tables", "montesinos", "run.log")).read()
for tangles, crossings in ((3, 28), (4, 28), (5, 28), (6, 28), (7, 26)):
    check(f"Montesinos rings of {tangles} tangles up to {crossings} crossings: no hit",
          re.search(rf"t{tangles}_n{crossings}_s3_5_7 ended .*: 0 hit lines", run) is not None)

print("--- paper.tex")
tex_path = os.path.join(HERE, "paper.tex")
tex = open(tex_path).read()
found = set()


def fill(match):
    name = match.group(1)
    found.add(name)
    body = blocks.get(name)
    if name in taken_from_text:
        skip(f"block '{name}' of paper.tex is what this script computes", "the table from which it is made")
        return f"% BEGIN GENERATED {name}\n" + match.group(2).strip("\n") + f"\n% END GENERATED {name}"
    check(f"block '{name}' of paper.tex", body is not None and ("--write" in sys.argv or match.group(2).strip("\n") == body))
    return f"% BEGIN GENERATED {name}\n{body}\n% END GENERATED {name}"


# Inside a verbatim environment the marks stand outside of it, so that they are not printed.
tex_new = re.sub(r"% BEGIN GENERATED ([^\n]*)\n(.*?)% END GENERATED \1(?=\n)",
                 lambda m: fill(m) if "\\begin{verbatim}" not in m.group(2) else
                 fill(re.match(r"(?s)% BEGIN GENERATED ([^\n]*)\n\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}", m.group(0)))
                 .replace("\n", "\n\\begin{verbatim}\n", 1).replace("\n% END", "\n\\end{verbatim}\n% END"),
                 tex, flags=re.S)
if "--write" in sys.argv:
    open(tex_path, "w").write(tex_new)
print("blocks made but not used in paper.tex:", sorted(set(blocks) - found))
if "--show" in sys.argv:
    for name, body in blocks.items():
        print(f"==== {name}\n{body}")
print(f"\n{'ALL CHECKS PASSED' if not failures else 'FAILURES: ' + str(failures)}  ({time.time() - start:.0f} seconds)")
sys.exit(1 if failures else 0)
