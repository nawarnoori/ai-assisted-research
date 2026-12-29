"""Check every explicit claim of paper.tex (Paper A, version h).

It supports every statement of the paper about explicit knots and braids; README.md lists which.

Run from this folder, with Regina's Python package (version 7.4) installed in the folder pylib:

  docker run --rm --network none --cpus=2 --memory=4g -v "$PWD":/r:ro sagemath/sagemath:latest sage -python /r/verify.py

Another folder for Regina can be given with --regina FOLDER. The programs and the data lie in the folders code and
outputs; the script joins them into one temporary tree with the layout of the original collection of files.
A check that needs a file which is not part of this folder (see LARGE-FILES.md, and the section "Public tables that are not
included" of README.md) is reported as SKIPPED.

The script has three layers.
1. It runs the three scripts of the separate drafts (paper-1/verify.py, paper-2/verify.py and
   paper-3/verify.py) unchanged, against their own texts. Every check they make counts here too.
2. It takes the tables, codes and numbers which those scripts compute, changes them into the
   notation of the merged paper, adds the tables that only the merged paper has, and compares all
   of them with the blocks of paper.tex between "BEGIN GENERATED name" and "END GENERATED name".
   It also checks by computation every formula whose notation was changed in the merge.
3. It runs code/version-f/checks.py, which checks what is new in version f with separately written code. That file
   computes Table 10, which replaces the table of glued knots of paper-2/verify.py.

Options: --write fills the blocks of paper.tex; --facts prints the facts behind the prose;
--quick FILE reuses the results of layer 1 saved in FILE (made by an earlier run with --save FILE).
"""
import contextlib
import csv
import gzip
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(os.path.abspath(__file__)).parent


def joined_tree():
    """Make a temporary folder with links to all files of code and outputs, so that the paths of the original
    collection of files (which the paper also uses) work. A file of large size that was rebuilt and put under
    outputs at its path is found in the same way."""
    tree = Path(tempfile.mkdtemp(prefix="paper-a-"))
    for base in (HERE / "code", HERE / "outputs"):
        for folder, _, names in os.walk(base):
            target = tree / Path(folder).relative_to(base)
            target.mkdir(parents=True, exist_ok=True)
            for name in names:
                if not (target / name).exists():
                    os.symlink(os.path.join(folder, name), target / name)
    regina = Path(sys.argv[sys.argv.index("--regina") + 1]).resolve() if "--regina" in sys.argv else HERE / "pylib"
    if regina.is_dir():
        os.symlink(regina, tree / "knot-tables" / "pylib")
    return tree


os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
if "KNOT_TREE" not in os.environ:                # the runs of the three older scripts inherit this tree
    os.environ["KNOT_TREE"] = str(joined_tree())
WORK = Path(os.environ["KNOT_TREE"])
START = time.time()


# ---------------------------------------------------------------- layer 1: the three old scripts

class Counter:
    """Passes output through and counts the lines that report a passed or a failed check."""

    def __init__(self, stream):
        self.stream, self.good, self.bad, self.rest, self.skipped = stream, 0, 0, "", 0

    def write(self, text):
        self.stream.write(text)
        *lines, self.rest = (self.rest + text).split("\n")
        for line in lines:
            self.skipped += bool(re.match(r"(\[ *[\d.]+s\] )?SKIPPED", line))
            self.good += bool(re.match(r"(ok  |\[ *[\d.]+s\] PASS:)", line))
            self.bad += bool(re.match(r"(FAILED  |\[ *[\d.]+s\] FAIL:|FAILED [^ ])", line))

    def flush(self):
        self.stream.flush()


def run_part(number, target):
    """Run paper-NUMBER/verify.py in this process and save what the merged paper needs."""
    path = WORK / f"paper-{number}" / "verify.py"
    source = path.read_text()
    sys.argv = [str(path)]
    space = {"__name__": "__main__", "__file__": str(path)}
    if number == 2:
        line = "    rows = check_glued(bases)\n"  # keep the list of glued knots, which that script does not store
        assert source.count(line) == 1
        source = source.replace(line, line + "    globals()['GLUED_ROWS'] = rows\n")
    counter = Counter(sys.stdout)
    code = 0
    with contextlib.redirect_stdout(counter):
        try:
            exec(compile(source, str(path), "exec"), space)
        except SystemExit as stop:
            code = int(stop.code or 0)
    result = {"code": code, "good": counter.good, "bad": counter.bad, "skipped": counter.skipped}
    if number == 1:
        result["blocks"] = space["blocks"]
        result["several"] = [[k["seed"], k["how"], k["signature"]] for k in space["knots"] if k["how"] in "34"]
    if number == 2:
        result["blocks"] = space["BLOCKS"]
        codes = {(path, title): pd for path, title, pd, _ in space["glued_knots"]()}
        result["glued"] = {}
        for modulus, found in space["GLUED_ROWS"].items():
            if modulus > 5:
                drawn, _, title, path = min(found)
                result["glued"][modulus] = [title, [list(map(int, c)) for c in codes[path, title]]]
    if number == 3:
        result["fractions"] = {}
        for name in space["DATA"]["knots"]:
            if name.startswith("tangle "):
                seed, crossing, word = name[7:].split(":")
                turned = [(space["EXCHANGE"][side], n) for side, n in space["letters"](word)]
                result["fractions"][f"{seed}:{crossing}:{word}"] = list(space["tangle_fraction"](turned))
    Path(target).write_text(json.dumps(result))


if "--part" in sys.argv:
    run_part(int(sys.argv[2]), sys.argv[3])
    sys.exit(0)

FAILURES = []
PASSED = 0
SKIPPED = []


def skip(text, files, guide="LARGE-FILES.md"):
    """Report a check that is left out because files are not part of this folder."""
    SKIPPED.append(text)
    print(f"SKIPPED {text} (needs {', '.join(files)}; see {guide})", flush=True)


def missing(*names):
    return [name for name in names if not (WORK / name).exists()]


# Extracts of the tables of B. Burton. They are not included, because they are the work of other people. The first group gives
# the 89 knots for 5 and two knots for 6; without it the script takes them from the tables that the paper prints. The second
# group gives the signatures of the census knots from which they are drawn again. The third group holds the sorted hits of the tests (a) and (b).
KNOTS = missing("knot-tables/twist/all-lengths/new_knots_registry.csv", "knot-tables/tangle-all/new_knots_all_tangles.csv",
                "knot-tables/twist/all-lengths/twisted_knots.csv", "found/small-knots/twisted-A-triples.txt",
                "found/small-knots/mod5-twisted-search-C.txt")
SEEDS = missing("knot-tables/tangle-all/seeds_for_hits.csv", "check-outputs/settle-2026-12-24/L_seeds.json", "knot-tables/twist/seeds_hosts_ordered.csv")
HITS = missing("check-outputs/all_tangles_by_complement_upto19_2026-12-25.json", "check-outputs/all_lengths_hits_by_complement_2026-12-25.json")
SCAN = missing("knot-tables/scan_mod5_17to19.log")
CENSUS = missing("knot-tables/moduli/rust_upto16.csv", "knot-tables/moduli/rust_17n-hyp.csv", "knot-tables/moduli/rust_18n-hyp.csv",
                 "knot-tables/moduli/rust_19n-hyp.csv", "knot-tables/moduli/upto16.csv", "knot-tables/moduli/python_partial_17_18.csv")
RECORDED = missing("knot-tables/homfly/recorded.csv")
TANGLES = missing("knot-tables/twist/tangles_recorded.csv")


def skip_table(text, files):
    skip(text, files, "README.md")


def printed_block(name):
    """The text of a block of paper.tex, without the lines of the verbatim environment."""
    body = re.search(r"% ?BEGIN GENERATED " + re.escape(name) + r"\n(.*?)% ?END GENERATED", (HERE / "paper.tex").read_text(), re.S).group(1)
    return body.replace("\\begin{verbatim}\n", "").replace("\\end{verbatim}\n", "").strip("\n")


def check(text, ok):
    global PASSED
    print(("ok      " if ok else "FAILED  ") + text, flush=True)
    if ok:
        PASSED += 1
    else:
        FAILURES.append(text)


def layer_one():
    folder = Path(tempfile.mkdtemp())

    def start(number):
        log = open(folder / f"{number}.log", "w")
        return subprocess.Popen([sys.executable, str(HERE / "verify.py"), "--part", str(number), str(folder / f"{number}.json")],
                                stdout=log, stderr=subprocess.STDOUT)
    # At most two at a time: paper 2 takes longest, papers 1 and 3 run beside it one after the other.
    two, one = start(2), start(1)
    one.wait()
    three = start(3)
    three.wait()
    two.wait()
    results = {}
    for number in (1, 2, 3):
        print(f"\n=============== output of paper-{number}/verify.py")
        print((folder / f"{number}.log").read_text())
        file = folder / f"{number}.json"
        results[str(number)] = json.loads(file.read_text()) if file.exists() else None
    return results


if "--quick" in sys.argv:
    old = json.loads(Path(sys.argv[sys.argv.index("--quick") + 1]).read_text())
    print("*** layer 1 was NOT run: its results are read from a file ***")
else:
    old = layer_one()
if "--save" in sys.argv:
    Path(sys.argv[sys.argv.index("--save") + 1]).write_text(json.dumps(old))

print("=============== checks of the merged paper")
for number in "123":
    part = old[number]
    check(f"paper-{number}/verify.py ran to its end with {part and part['good']} checks passed and {part and part['bad']} failed",
          part is not None and part["code"] == 0 and part["bad"] == 0 and part["good"] > (30 if CENSUS or KNOTS or RECORDED else 50))
if None in old.values():
    sys.exit(1)

# ---------------------------------------------------------------- layer 2: tools

# The functions of paper-1/verify.py stand before the line "blocks = {}"; only they are loaded here.
sys.path.insert(0, str(WORK / "knot-tables" / "pylib"))
tools = {"__name__": "tools", "__file__": str(WORK / "paper-1" / "verify.py")}
exec((WORK / "paper-1" / "verify.py").read_text().split("\nblocks = {}\n")[0], tools)
from sage.all import I, LaurentPolynomialRing, Matrix, PolynomialRing, QQbar, ZZ, sqrt  # noqa: E402

R, t, P = tools["R"], tools["t"], tools["P"]
h = (1 - t) * (1 - t**3) * (1 + t**2)
theta = 1 - t + t**2
f = h * theta


def in_theta(text):
    """The polynomial 1 - t + t^2 is written s in Paper 1 and theta here."""
    return re.sub(r"\\,s(?![a-z])", r"\\,\\theta", text)


def tt(name):
    return "\\texttt{" + name.replace("_", "\\_") + "}"


def verbatim(lines):
    return "\\begin{verbatim}\n" + "\n".join(lines) + "\n\\end{verbatim}"


blocks = {}
for name, body in old["1"]["blocks"].items():
    if not name.startswith("beyond"):
        blocks[name] = in_theta(body)
for name, body in old["2"]["blocks"].items():
    assert name not in blocks
    if not name.startswith(("compare", "table_compare")):
        blocks[name] = body

# ---------------------------------------------------------------- the knot M and the pieces of the glued knots

regina, regina_jones = tools["regina"], tools["regina_jones"]


def solid_torus(link):
    """True if the knot is the unknot: no crossing is left, or its complement is a solid torus."""
    link = regina.Link(link)
    link.simplify()
    if link.size() == 0:
        return True
    space = link.complement()
    space.simplify()
    return space.isSolidTorus()


# The stored drawing of M begins with a loop, the crossing (60,59,1,60). The paper prints the drawing without this loop.
record = json.loads((WORK / "knot-tables/twist/pieces/adjacent3_borromean.json").read_text())
code_30 = [list(map(int, c)) for c in record["pd_code"]]
marked_30 = [int(k) for k in record["crossings_to_exchange"]]
check("the first crossing of the stored drawing of M is a loop: (60,59,1,60)", code_30[0] == [60, 59, 1, 60] and 0 not in marked_30)
code_29 = [[1 if arc == 59 else arc for arc in c] for c in code_30[1:]]
marked = [k - 1 for k in marked_30]
M_30, M_29 = regina.Link.fromPD(code_30), regina.Link.fromPD(code_29)
V_M = regina_jones(M_29)
check("the drawing of M with 29 crossings has the same Jones and HOMFLY-PT polynomials as the one with 30, and neither is 1",
      M_29.countComponents() == 1 and V_M == regina_jones(M_30) != 1
      and str(M_29.homflyAZ()) == str(M_30.homflyAZ()) != "1")
without_loop = regina.Link(M_30)
without_loop.r1(without_loop.crossing(0))
check("one Reidemeister move removes the loop and gives the printed drawing",
      without_loop.size() == 29 and without_loop.knotSig() == M_29.knotSig())
check("the own bracket program gives the same Jones polynomial for the printed code", tools["own_jones"](code_29) == V_M)
subsets = [[c for bit, c in enumerate(marked) if number >> bit & 1] for number in range(1, 8)]


def with_changes(link, places):
    link = regina.Link(link)
    for place in places:
        link.change(link.crossing(place))
    return link


check(f"changing any of the 7 non-empty sets of the crossings {marked} of the printed drawing of M gives the unknot",
      all(solid_torus(with_changes(M_29, places)) for places in subsets))
signs = [M_29.crossing(c).sign() for c in marked]
check(f"the three marked crossings of M have the same sign: {signs}", len(set(signs)) == 1)
blocks["pd_M"] = verbatim([" ".join(str(tuple(c)).replace(" ", "") for c in code_29[k:k + 6]) for k in range(0, 29, 6)]
                          + [f"marked crossings (counted from 0): {marked}"])
assert "\\newcommand{\\crossingsM}{30}\n" in blocks["macros"] and "\\newcommand{\\crossingsMsimplified}{29}\n" in blocks["macros"]
blocks["macros"] = blocks["macros"].replace("\\crossingsM}{30}", "\\crossingsM}{29}").replace("\\newcommand{\\crossingsMsimplified}{29}\n", "")

# ---------------------------------------------------------------- the knots outside the census

def printed_candidates():
    """The 89 knots for 5 and the two knots for 6 as the paper prints them, for use without the lists made from the census."""
    signature_of = dict(re.findall(r"^ *(\d+) (\S+)$", printed_block("outside signatures"), re.M))
    found, kind = [], "row"
    for line in printed_block("outside table").split("\n"):
        several = re.search(r"crossings (.*) replaced by (.*)\}", line)
        if line == "\\midrule":
            kind = {"row": "tangle", "tangle": "several"}[kind]
        elif several:                                # this line belongs to the knot of the line before
            places_, fractions = (re.findall(r"\$([^$]*)\$", several.group(i)) for i in (1, 2))
            found[-1] = (kind, found[-1][1], tuple(map(int, places_)), tuple(fractions), found[-1][4])
        else:
            number_, seed, crossing, how = [x.strip() for x in line.split("&")][:4]
            found.append((kind, seed[8:-1].replace("\\_", "_"), crossing.strip("$"), how, signature_of[number_]))
    signature_six = dict(re.findall(r"^\((\d)\)  (\S+)$", printed_block("sigs_six"), re.M))
    for line in printed_block("six rows").split("\n"):
        number_, seed, crossing, how = [x.strip() for x in line.split("&")][:4]
        found.append(("row", seed[8:-1].replace("\\_", "_"), crossing.strip("$"), how, signature_six[number_]))
    return found


registry = [] if KNOTS else [line.rstrip("\n").split(",") for line in open(WORK / "knot-tables/twist/all-lengths/new_knots_registry.csv")]
tangles = [] if KNOTS else [row for row in csv.reader(open(WORK / "knot-tables/tangle-all/new_knots_all_tangles.csv")) if not row[0].startswith("#")]
candidates = []
if KNOTS:
    candidates = printed_candidates()
    skip_table("the names, crossings, fractions and signatures of the 89 knots for 5 and of two knots for 6 are those of the project's lists; "
               "the checks below take them from the tables that the paper prints", KNOTS)
for part in registry:
    seed, crossing, j, _ = part[2].split(":")
    k = 2 * int(j) - 1
    candidates.append(("row", seed, crossing, f"${'+' if k > 0 else '-'}{abs(k)}$", part[5]))
steps_of = {}


def fraction_of(word):
    """The project's words exchange the letters h and v of the paper. Returns the steps in the convention of the
    paper (h adds to the fraction, v adds to its inverse) and the fraction."""
    steps = [({"h": "v", "v": "h"}[side], int(n)) for side, n in re.findall(r"([hv])(-?\d+)", word)]
    p, q = (0, 1) if steps[0][0] == "h" else (1, 0)
    for side, n in steps:
        p, q = (p + n * q, q) if side == "h" else (p, q + n * p)
    return steps, ((p, q) if q > 0 else (-p, -q))


for _, _, signature, source, _, kind, _ in tangles:
    seed, crossing, word = source.split(":")
    steps_of[seed, crossing], (p, q) = fraction_of(word)
    if kind == "row":                                # a row of the test (a): the fraction is k or 1/k
        k = p if q == 1 else p * q
        candidates.append(("row", seed, crossing, f"${'+' if k > 0 else '-'}{abs(k)}$", signature))
    else:
        candidates.append(("tangle", seed, crossing, f"${p}$" if q == 1 else f"${p}/{q}$", signature))

# For the knots made by replacing several crossings, the search files give "crossing:direction:n" for each
# place. n = 1 means that the crossing stays as it is. In the convention of the paper a row in direction 1
# has fraction n and a row in direction 0 has fraction 1/n; this is tested further down.
places = {}
for name in ("found/small-knots/twisted-A-triples.txt", "found/small-knots/mod5-twisted-search-C.txt",
             "check-outputs/regina_only_new_knot_for_5_hosts_night.txt") if not KNOTS else ():
    for seed, found in re.findall(r"=== (\S+) twisted at ((?:\d+:\d:-?\d+ ?)+):", (WORK / name).read_text()):
        assert seed not in places
        places[seed] = [tuple(map(int, place.split(":"))) for place in found.split()]


def fraction(direction, n):
    p, q = (n, 1) if direction == 1 else ((1, n) if n > 0 else (-1, -n))
    return f"{p}" if q == 1 else f"{p}/{q}"


# The smallest drawings known now are in twisted_knots.csv. Paper 1 has larger drawings of two of these knots; that they
# show the same knots is checked further down.
several_drawn = [] if KNOTS else old["1"]["several"]
smallest = {} if KNOTS else {f[0]: f[3] for f in csv.reader(open(WORK / "knot-tables/twist/all-lengths/twisted_knots.csv"))}
assert set(smallest) == {seed for seed, _, _ in several_drawn}
for seed, how, _ in several_drawn:
    signature = smallest[seed]
    changed = [place for place in places[seed] if place[2] != 1]
    candidates.append(("several", seed, tuple(c for c, _, _ in changed), tuple(fraction(d, n) for _, d, n in changed), signature))



def complement_shape(link):
    """Signature of the canonical cell decomposition of the complement (SnapPea kernel). Equal signatures prove
    that the complements are homeomorphic, so that the knots are equal up to mirror image."""
    for attempt in range(200):
        space = tools["regina"].SnapPeaTriangulation(link.complement())
        if attempt:
            space.randomise()
        if space.solutionType() == tools["regina"].SnapPeaTriangulation.Solution.Geometric:
            return tools["regina"].Triangulation3(space.canonise()).isoSig()
    return None


census_poly, census_shape = {}, {}
for name in ("17nh_1956596", "19nh_026709103", "19nh_089725130", "19nh_093843735"):
    signature = dict(line.split() for line in old["1"]["blocks"]["four signatures"].split("\n"))[name]
    link = tools["link_of"](signature)
    census_poly[name] = (tools["normal"](tools["regina_jones"](link)), tools["homfly"](link))
    census_shape[name] = complement_shape(link)

outside, six = [], []
for kind, seed, crossing, how, signature in candidates:
    link = tools["link_of"](signature)
    V = tools["regina_jones"](link)
    g = tools["content"](V)
    same = tools["own_jones"](tools["pd_of"](link)) == V and link.countComponents() == 1
    V = tools["normal"](V)
    volume = tools["volume"](link)
    knot = dict(kind=kind, seed=seed, crossing=crossing, how=how, signature=signature, size=link.size(), V=V,
                volume=volume, det=tools["determinant"](V), homfly=tools["homfly"](link), form=tools["factored"](V, g),
                shape=complement_shape(link))
    check(f"{seed} {crossing} {how}: {link.size()} crossings, Regina and own_jones agree, g = {g}, volume {volume}",
          same and g in (5, 6) and V != 1 and volume is not None and knot["form"] is not None
          and not tools["homfly_is_one_modulo"](link, 5))
    (outside if g == 5 else six).append(knot)
if KNOTS:
    skip_table("the drawings of Paper 1 and the listed ones show the same knots, for the knots made by replacing several crossings", KNOTS)
for seed, _, signature in several_drawn:
    knot = next(k for k in outside if k["kind"] == "several" and k["seed"] == seed)
    check(f"{seed}: the drawing of Paper 1 and the listed one ({knot['size']} crossings) show the same knot",
          complement_shape(tools["link_of"](signature)) == knot["shape"] is not None)

# ---------------------------------------------------------------- the knots drawn again from the census knots

sys.path.insert(0, str(WORK / "knot-tables"))
import twist_family  # noqa: E402  (project code: decodes knot signatures into crossings)


def with_rows(crossings, changes):
    """Replace crossings by rows. A crossing is its four arcs a, b, c, d anticlockwise, beginning at the lower
    strand. changes[c] = (p, q), the fraction of the tangle, with p or q equal to 1 or -1."""
    out, fresh = [], 10**6
    for number_, (a, b, c, d) in enumerate(crossings):
        if number_ not in changes:
            out.append((a, b, c, d))
            continue
        p, q = changes[number_]
        assert abs(p) == 1 or q == 1
        k, along = (abs(p), True) if q == 1 else (q, False)
        new = list(range(fresh, fresh + 2 * k))
        fresh += 2 * k
        if along:                                    # fraction k: the row runs from the arcs a, d to b, c
            low, high = [a] + new[:k - 1] + [b], [d] + new[k:2 * k - 1] + [c]
            row = [(low[i], low[i + 1], high[i + 1], high[i]) for i in range(k)]
        else:                                        # fraction 1/k: the row runs from the arcs a, b to d, c
            low, high = [a] + new[:k - 1] + [d], [b] + new[k:2 * k - 1] + [c]
            row = [(low[i], high[i], high[i + 1], low[i + 1]) for i in range(k)]
        out += row if p > 0 else [(y, z, w, x) for x, y, z, w in row]
    return out


def walk(crossings):
    """The places (crossing, position) at which the knot enters its crossings, in order, or None for a link."""
    where = {}
    for i, arcs in enumerate(crossings):
        for j, arc in enumerate(arcs):
            where.setdefault(arc, []).append((i, j))
    assert all(len(ends) == 2 for ends in where.values())
    place, order = (0, 0), []
    while True:
        order.append(place)
        leave = (place[0], (place[1] + 2) % 4)
        ends = where[crossings[leave[0]][leave[1]]]
        place = ends[1] if ends[0] == leave else ends[0]
        if place == (0, 0):
            return order if len(order) == 2 * len(crossings) else None


def link_from(crossings):
    order = walk(crossings)
    if order is None:
        return None
    total = len(order)
    label = {}
    for k, (i, j) in enumerate(order):
        label[i, j], label[i, (j + 2) % 4] = k + 1, (k + 1) % total + 1
    code = []
    for i, start in sorted((i, j) for i, j in order if j % 2 == 0):       # the lower strand uses the places 0 and 2
        code.append([label[i, (start + k) % 4] for k in range(4)])
    return tools["regina"].Link.fromPD(code)


def opposite(crossings, c, along):
    """Do the two strands of a row at crossing c run in opposite directions?"""
    enters = {j for i, j in walk(crossings) if i == c}
    first_end = {0, 3} if along else {0, 1}
    return len(enters & first_end) == 1


if SEEDS:
    skip_table("each knot of the table, drawn again from its census knot with the printed crossings and fractions, is the listed knot", SEEDS)
else:
    census_signature = dict(line.strip().split(",")[:2] for line in open(WORK / "knot-tables/tangle-all/seeds_for_hits.csv"))
    census_signature.update(json.loads((WORK / "check-outputs/settle-2026-12-24/L_seeds.json").read_text()))
    recorded = dict(line.strip().split(",")[:2] for line in open(WORK / "knot-tables/twist/seeds_hosts_ordered.csv") if line.count(",") >= 1)


def with_tangle(crossings, c, steps):
    """Replace the crossing c by the rational tangle built by the steps of the paper: from [0] (first step h) or
    [infinity] (first step v), h adds crossings on the right and v adds crossings at the bottom."""
    out, fresh = [arcs for i, arcs in enumerate(crossings) if i != c], 2 * 10**6
    ends = {"bl": crossings[c][0], "br": crossings[c][1], "tr": crossings[c][2], "tl": crossings[c][3]}
    for side, n in reversed(steps):                  # the last step is the outermost one
        moved = ("br", "tr") if side == "h" else ("bl", "br")
        for _ in range(abs(n)):
            new = {place: fresh + i for i, place in enumerate(moved)}
            fresh += 2
            if side == "h":                          # the new crossing lies to the right of what is inside
                tile = (new["br"], ends["br"], ends["tr"], new["tr"])
            else:                                    # the new crossing lies below what is inside
                tile = (ends["bl"], ends["br"], new["br"], new["bl"])
            out.append(tile if n > 0 else tile[1:] + tile[:1])
            ends.update(new)
    pairs = (("tl", "tr"), ("bl", "br")) if steps[0][0] == "h" else (("tl", "bl"), ("tr", "br"))
    for x, y in pairs:
        one, two = ends[x], ends[y]
        out = [tuple(one if arc == two else arc for arc in arcs) for arcs in out]
        ends = {place: one if arc == two else arc for place, arc in ends.items()}
    return out


def rebuilt(seed, changes):
    """Signature of the complement of the knot drawn again from the census knot, or None if the result is a link."""
    link = link_from(with_rows(twist_family.decode(census_signature[seed])[0], changes))
    return complement_shape(link) if link is not None and link.countComponents() == 1 else None


# All comparisons below are by the canonical decomposition of the complement, because different knots of the table
# can have the same HOMFLY-PT polynomial.


def pair(text):
    p, _, q = text.strip("$+").partition("/")
    return int(p), int(q or 1)


if KNOTS and not SEEDS:
    skip_table("the knots made by a tangle, drawn again from the steps of the tangle", KNOTS)
for k in outside if not SEEDS and not KNOTS else ():
    if k["kind"] == "tangle":
        link = link_from(with_tangle(twist_family.decode(census_signature[k["seed"]])[0], int(k["crossing"]),
                                     steps_of[k["seed"], k["crossing"]]))
        check(f"{k['seed']}: drawn again with the tangle of fraction {k['how']} at the crossing {k['crossing']}, it is the listed "
              "knot (same HOMFLY-PT polynomial, same canonical decomposition of the complement)",
              tools["homfly"](link) == k["homfly"] and complement_shape(link) == k["shape"] is not None)

for k in outside + six if not SEEDS else ():
    if k["kind"] == "row":                           # +k or -k: the row whose strands run in opposite directions
        n, diagram = pair(k["how"])[0], twist_family.decode(census_signature[k["seed"]])[0]
        c = int(k["crossing"])
        ways = [along for along in (True, False) if opposite(diagram, c, along)]
        shape = (n, 1) if ways[0] else ((1, n) if n > 0 else (-1, -n))
        check(f"{k['seed']}: drawn again with the row {n} at the crossing {c}, strands in opposite directions, it is the listed knot (same complement)",
              len(ways) == 1 and rebuilt(k["seed"], {c: shape}) == k["shape"] is not None)
    elif k["kind"] == "several":
        changes = {c: pair(x) for c, x in zip(k["crossing"], k["how"])}
        check(f"{k['seed']}: drawn again with the fractions {k['how']} at the crossings {k['crossing']}, it is the listed knot (same complement)",
              recorded[k["seed"]] == census_signature[k["seed"]] and rebuilt(k["seed"], changes) == k["shape"] is not None)
        diagram = twist_family.decode(census_signature[k["seed"]])[0]
        print("facts:", k["seed"], "strands in opposite directions:",
              [opposite(diagram, c, q == 1) if (p, q) != (-1, 1) else "crossing changed" for c, (p, q) in changes.items()])
    elif k["how"] in ("$3$", "$-1/11$"):             # these two fix which direction has fraction k and which 1/k
        p, q = pair(k["how"])
        turned = (q, p) if p > 0 else (-q, -p)
        c = int(k["crossing"])
        check(f"{k['seed']}: a row of fraction {p}/{q} at the crossing {c} gives the listed knot and the inverse fraction does not",
              rebuilt(k["seed"], {c: (p, q)}) == k["shape"] != rebuilt(k["seed"], {c: turned}))

if not SEEDS:
    same_direction = [k["seed"] for k in outside if k["kind"] == "several"
                      and not all(opposite(twist_family.decode(census_signature[k["seed"]])[0], c, pair(x)[1] == 1)
                                  for c, x in zip(k["crossing"], k["how"]) if x != "-1")]
    check(f"in some of the knots made by several rows the strands of a row run in the same direction, as the text says: {same_direction}",
          0 < len(same_direction) < 9)
else:
    skip_table("in some of the knots made by several rows the strands of a row run in the same direction, as the text says", SEEDS)
number = len(outside)
print("knots for 5 outside the census:", number, "by kind", {k: sum(o["kind"] == k for o in outside) for k in ("row", "tangle", "several")})
shapes = {k["shape"] for k in outside} | set(census_shape.values())
check("the canonical decompositions of the complements of these knots and of the four census knots are pairwise different",
      None not in shapes and len(shapes) == number + 4)
by_homfly = {}
for k in outside:
    by_homfly.setdefault(k["homfly"], []).append(k)
check("no knot of the table has the HOMFLY-PT polynomial of a census knot for 5", not {p for _, p in census_poly.values()} & set(by_homfly))
clashes = [members for members in by_homfly.values() if len(members) > 1]
polynomials = len(by_homfly)


def coverings(k, sheets):
    """The first homology groups of the coverings of the knot complement with the given number of sheets."""
    space = tools["regina"].Link.fromKnotSig(k["signature"]).complement()
    space.intelligentSimplify()
    group, found = space.group(), []
    group.intelligentSimplify()
    group.enumerateCovers(sheets, lambda cover: found.append(str(cover.abelianisation())))
    return tuple(sorted(found))


for members in clashes:
    lists, enough = [() for _ in members], None
    for sheets in range(2, 7):                       # all numbers of sheets from 2 to 6, also when fewer suffice
        lists = [one + (coverings(k, sheets),) for one, k in zip(lists, members)]
        if enough is None and len(set(lists)) == len(members):
            enough = sheets
    print("facts: numbers of coverings with 2 to 6 sheets", [(k["seed"], [len(found) for found in one]) for one, k in zip(lists, members)])
    check(f"same HOMFLY-PT polynomial, but told apart by the homology of the coverings with 2 to 6 sheets ({enough} sheets suffice): "
          f"{[(k['seed'], k['crossing'], k['how'], round(k['volume'], 5)) for k in members]}",
          enough is not None and len(set(lists)) == len(members) and all(len(one) == 5 for one in lists))


# Mutations: the file gives a drawing of one knot (crossings as in with_rows), four arcs, the crossings inside a circle
# that meets the drawing in these arcs, and a half turn of the inside. Everything is checked here from the drawing.

def regions(crossings):
    """Number of regions of a drawing on the sphere, and the two regions beside every arc."""
    where = {}
    for i, arcs in enumerate(crossings):
        for j, arc in enumerate(arcs):
            where.setdefault(arc, []).append((i, j))
    assert all(len(ends) == 2 for ends in where.values())
    across = {}
    for one, two in where.values():
        across[one], across[two] = two, one
    region, count = {}, 0
    for corner in across:                            # a region is followed from arc to arc along its boundary
        if corner not in region:
            while corner not in region:
                region[corner] = count
                i, j = across[corner]
                corner = (i, (j - 1) % 4)
            count += 1
    return count, {arc: {region[one], region[two]} for arc, (one, two) in where.items()}


def circle_is_good(crossings, arcs, inside):
    """Is there a circle that meets the drawing once in each of the four arcs, in this order, with these crossings inside?"""
    count, beside = regions(crossings)
    if count != len(crossings) + 2 or len(set(arcs)) != 4:       # Euler: the drawing is connected and lies on a sphere
        return False
    a, b, c, d = (beside[arc] for arc in arcs)
    corners = [(p, q, r, s_) for p in d & a for q in a & b for r in b & c for s_ in c & d]
    if not any(len(set(four)) == 4 for four in corners):         # the circle passes through four different regions
        return False
    for arc in {arc for arcs_ in crossings for arc in arcs_}:    # exactly the four arcs lead from inside to outside
        ends = [i in inside for i, arcs_ in enumerate(crossings) for x in arcs_ if x == arc]
        if (ends[0] != ends[1]) != (arc in arcs):
            return False
    return 2 <= len(inside) <= len(crossings) - 2


def half_turn(crossings, arcs, inside, turn):
    a, b, c, d = arcs
    goes_to = [{a: c, c: a, b: d, d: b}, {a: b, b: a, c: d, d: c}, {a: d, d: a, b: c, c: b}][turn]
    out = []
    for i, x in enumerate(crossings):
        if i in inside:
            x = [goes_to.get(arc, arc) for arc in x]
            if turn:                                 # seen from behind: other order of the arcs, other strand below
                x = [x[1], x[0], x[3], x[2]]
        out.append(tuple(x))
    return out


mutations = json.loads((WORK / "check-outputs/mutations_of_knots_for_5_2026-12-25.json").read_text())
shape_of_seed = {k["seed"]: k["shape"] for k in outside}
mutant_pairs = set()
for one in mutations:
    drawing, inside = [tuple(x) for x in one["drawing"]], set(one["inside"])
    after = half_turn(drawing, one["arcs"], inside, one["turn"])
    ok = (circle_is_good(drawing, one["arcs"], inside) and regions(after)[0] == len(after) + 2
          and complement_shape(link_from(drawing)) == shape_of_seed[one["from"]] is not None
          and complement_shape(link_from(after)) == shape_of_seed[one["to"]] is not None)
    check(f"one mutation ({len(inside)} of {len(drawing)} crossings inside, {one['what']}) leads from {one['from']} to {one['to']}", ok)
    if ok:
        mutant_pairs.add(frozenset((one["from"], one["to"])))


# Hyperbolicity: an ideal triangulation of the complement with a strict angle structure, tested in fractions.

def strict_angles(link):
    """Look for an ideal triangulation of the complement with all angles positive, sum 1 (in units of pi) in each
    tetrahedron and sum 2 around each edge. Regina proposes the angles; all conditions are tested here."""
    regina = tools["regina"]
    for attempt in range(200):
        space = link.complement()
        space.simplify()
        if space.countVertices() == 1 and space.hasStrictAngleStructure():
            break
    else:
        return False
    proposal = space.strictAngleStructure()
    angle = [[Fraction(str(proposal.angle(i, j))) for j in range(3)] for i in range(space.size())]
    cusp = space.vertex(0).buildLink()
    good = (space.isOrientable() and space.isConnected() and space.isIdeal() and not space.hasBoundaryFacets()
            and cusp.isOrientable() and cusp.isClosed() and cusp.eulerChar() == 0
            and all(x > 0 for three in angle for x in three) and all(sum(three) == 1 for three in angle))
    around = {}
    for i in range(space.size()):
        for x in range(4):
            for y in range(x + 1, 4):                # the angle number j belongs to the edge 0(j+1) and to the opposite edge
                j = y - 1 if x == 0 else 5 - x - y
                edge = space.tetrahedron(i).edge(x, y).index()
                around[edge] = around.get(edge, 0) + angle[i][j]
    return good and len(around) == space.countEdges() and all(total == 2 for total in around.values())


proved = [k["seed"] for k in outside if strict_angles(tools["link_of"](k["signature"]))]
check(f"the complements of {len(proved)} knots of the table have an ideal triangulation with a strict angle structure, tested in fractions",
      len(proved) == len(outside))
check("the two knots for 6 are different and are the knots 3 and 4 of the table for 6",
      len({k["homfly"] for k in six}) == 2 and [k["signature"] for k in six] ==
      [line.split()[1] for line in old["2"]["blocks"]["sigs_six"].split("\n") if line.startswith(("(3)", "(4)"))])
count_file = (WORK / "check-outputs/count_distinct_knots_for_5_2026-12-25_after_referee_U.txt").read_text()
check(f"the number {number} is the one in the project's count file",
      f"different knots for 5 outside the tables: {number}\n" in count_file)
sizes = [k["size"] for k in outside]
check("the numbers of knots by crossings are those in the count file",
      f"by crossings of the smallest drawing found: {[(v, sizes.count(v)) for v in sorted(set(sizes))]}\n" in count_file)
check("determinants of the knots for 5 are 1 or -1 modulo 120", all(k["det"] % 120 in (1, 119) for k in outside))
check("f divides V - 1 for all knots for 5 and 6 (the form with the factor f exists)", all(k["form"] for k in outside + six))
check("no drawing has fewer than 20 crossings", min(k["size"] for k in outside + six) == 20)


def theta_divides_twice(k):
    return (k["V"] - 1).quo_rem(f * theta)[1] == 0


without = [k for k in outside if not theta_divides_twice(k)]
check("f theta divides V - 1 for the knots of the test (a), also for the two knots for 6",
      all(theta_divides_twice(k) for k in outside + six if k["kind"] == "row"))
check("f theta divides V - 1 for the four census knots", all((V - 1).quo_rem(f * theta)[1] == 0 for V, _ in census_poly.values()))
rank = {"row": 0, "tangle": 1, "several": 2}


def listed(items):
    return ", ".join(items[:-1]) + " and " + items[-1]


def quotient(form):
    """(V - 1)/(5f) from the text of V = 1 + 5 t^k f (...); tools["factored"] has checked the factorization."""
    sign, power, rest = re.fullmatch(r"1([+-])5(t?(?:\^\{-?\d+\})?)\\,f(.*)", in_theta(form)).groups()
    return ("-" if sign == "-" else "") + (power + rest if power else rest.removeprefix("\\,"))


outside.sort(key=lambda k: (rank[k["kind"]], k["size"], k["seed"]))
rows, last = [], "row"
for i, k in enumerate(outside, 1):
    k["number"] = i
    if k["kind"] != last:
        rows.append("\\midrule")
        last = k["kind"]
    several = k["kind"] == "several"
    crossing, how = ("", "") if several else (f"${k['crossing']}$", k["how"])
    rows.append(f"{i} & {tt(k['seed'])} & {crossing} & {how} & {k['size']} & {k['volume']:.4f} & {k['det']} & "
                f"${quotient(k['form'])}$ \\\\")
    if several:
        rows[-1] += "*"
        rows.append(f" & \\multicolumn{{7}}{{l}}{{\\quad crossings {listed([f'${c}$' for c in k['crossing']])} replaced by "
                    f"{listed([f'${x}$' for x in k['how']])}}} \\\\")
blocks["outside table"] = "\n".join(rows)
blocks["outside signatures"] = verbatim([f"{k['number']:2d} {k['signature']}" for k in outside])
blocks["six rows"] = "\n".join(f"{i} & {tt(k['seed'])} & ${k['crossing']}$ & {k['how']} & ${in_theta(k['form'])}$ \\\\"
                               for i, k in zip((3, 4), six))
values = sorted(set(sizes))
blocks["outside sizes"] = (f"{listed([f'${v}$' for v in values])} crossings\n"
                           f"are {listed([f'${sizes.count(v)}$' for v in values])}, in this order.")
blocks["outside macros"] = "\n".join(f"\\newcommand{{\\{a}}}{{{b}}}" for a, b in (
    ("knotsOutside", number), ("knotsOutsidePolynomials", polynomials), ("knotsOutsideOther", number - sizes.count(20)), ("knotsOutsideTwenty", sizes.count(20))))
shared = {name: [k["number"] for k in outside if k["V"] == V] for name, (V, _) in census_poly.items()}
print("facts: shared Jones polynomials", shared, "| 20-crossing drawings", [k["number"] for k in outside if k["size"] == 20])
print("facts: knots for which f theta does not divide V - 1:", [(k["number"], k["seed"]) for k in without])
print("facts: numbers of knots by crossings", {v: sizes.count(v) for v in values})
print("facts: different Jones polynomials among them:", len({k["V"] for k in outside}))
print("facts: the knots for 6 have volumes", [k["volume"] for k in six])

# ---------------------------------------------------------------- layer 3: what is new in version f

sys.path.insert(0, str(HERE / "code" / "version-f"))
import checks as version_f  # noqa: E402
print("--- version f")
new_blocks = version_f.run(check, regina, solid_torus, strict_angles, (HERE / "paper.tex").read_text(), skip_table)
new_facts = new_blocks.pop("facts")
blocks.update(new_blocks)

# ---------------------------------------------------------------- hyperbolic structures (numerical)

six_lines = [line.split() for line in old["2"]["blocks"]["sigs_six"].split("\n") if line.startswith("(")]
for label, signature in six_lines:
    link = tools["link_of"](signature)
    V = tools["regina_jones"](link)
    divides = (V - 1).quo_rem(f * theta)[1] == 0
    volume = tools["volume"](link)
    check(f"the knot {label} for 6: the SnapPea kernel finds a hyperbolic structure, volume {volume}; f theta divides V - 1: {divides}",
          volume is not None and divides == (label != "(1)"))
glued_record = {}                                    # the project's run of 23 December, for the large knots
for names, kind in re.findall(r"(\S+): \d+ crossings after simplifying; SnapPea says ([a-z ]+)",
                              (WORK / "check-outputs/hyperbolic_glued_knots.txt").read_text()):
    glued_record[names] = kind.strip() == "geometric"
check("the earlier run found a hyperbolic structure for the glued knots for 10, 15 and 25",
      all(glued_record[x] for x in ("piece_mod5+14nh_08463", "piece_mod5+17nh_2646527", "piece_mod5+piece_mod5")))

# ---------------------------------------------------------------- formulas whose notation was changed

print("--- notation")
S = LaurentPolynomialRing(ZZ, "s")
s = S.gen()


def matrix(*rows):
    return Matrix(S, rows)


C = {1: matrix([-s**2, -s], [0, 1]), 2: matrix([1, 0], [-s, -s**2])}
C[-1], C[-2] = [Matrix(S, C[i].inverse()) for i in (1, 2)]
D = matrix([1, 0], [0, -s**-1])
check("diag(1, -1/s) turns C(sigma_1), C(sigma_2) into the matrices with entries -t, 1, 0, 1 and 1, 0, t, -t",
      D.inverse() * C[1] * D == matrix([-s**2, 1], [0, 1]) and D.inverse() * C[2] * D == matrix([1, 0], [s**2, -s**2]))
one = matrix([1, 0], [0, 1])
check("C(Delta^2) = t^3 I with t = s^2", (C[1] * C[2] * C[1])**2 == s**6 * one == (C[1] * C[2])**3)
check("the eigenvalues of C(sigma_1 sigma_2) are t times the primitive cube roots of unity",
      (C[1] * C[2])**2 + s**2 * C[1] * C[2] + s**4 * one == 0)


def braid_code(word, strands):
    """Planar diagram code of the closure of a braid, for a knot; own_jones needs edges numbered along the knot."""
    here = [[None, None] for _ in word]              # at each letter: labels of the edges in the left and right place
    position, letter, label = 0, 0, 1
    codes = [dict() for _ in word]
    for _ in range(strands):
        for k, x in enumerate(word):
            i = abs(x) - 1
            if position in (i, i + 1):
                side = position - i
                codes[k][side] = label
                label += 1
                position = i + 1 - side
    if position != 0 or label != 2 * len(word) + 1 or any(len(c) != 2 for c in codes):
        return None
    n = 2 * len(word)
    after = lambda e: e % n + 1
    out = []
    for x, c in zip(word, codes):
        left, right = c[0], c[1]                     # incoming edges at the bottom
        if x > 0:                                    # the strand from bottom left is the upper one
            out.append([right, after(left), after(right), left])
        else:
            out.append([left, right, after(left), after(right)])
    return out


def trace_formula(word):
    M = one
    for x in word:
        M = M * C[x]
    e = sum(1 if x > 0 else -1 for x in word)
    value = s**e * (s**2 + s**-2 + M.trace())
    assert all(int(k) % 2 == 0 for k in value.dict())
    return R({int(k) // 2: int(c) for k, c in value.dict().items()})


rng = random.Random(5)
tested = 0
agree = True
while tested < 60:
    word = [rng.choice([1, 2, -1, -2]) for _ in range(rng.randrange(2, 11))]
    code = braid_code(word, 3)
    if code is None:
        continue
    tested += 1
    agree &= tools["regina_jones"](tools["regina"].Link.fromPD(code)) == trace_formula(word)
check("Birman's trace formula with C and t = s^2 agrees with Regina on 60 random closed 3-braids", agree)
check("the closure of sigma_1^3 sigma_2 has V = t + t^3 - t^4", trace_formula([1, 1, 1, 2]) == t + t**3 - t**4)
# HOMFLY-PT polynomial of the trefoil, as printed, at a = t, z^2 = t - 2 + 1/t
check("P = 2a^2 - a^4 + a^2 z^2 at a = t, z = t^(1/2) - t^(-1/2) is t + t^3 - t^4",
      2 * t**2 - t**4 + t**2 * (t - 2 + t**-1) == t + t**3 - t**4)
hp, fp, tp = P(h.dict()), P(f.dict()), P(theta.dict())
x = P.gen()
check("h = (t^3 - 1)(t - 1)(t^2 + 1), the form used by Aiello, Baader and Ferretti", hp == (x**3 - 1) * (x - 1) * (x**2 + 1))
check("f is the polynomial f of paper-1/verify.py", f == tools["f"])
check("f = h theta written out", fp == P([1, -2, 3, -4, 4, -4, 3, -2, 1]))
zeta = QQbar.zeta(6)
check("theta(zeta) = 0, h(zeta) = 2, i sqrt 3 = 2 zeta - 1", tp(zeta) == 0 and hp(zeta) == 2 and 2 * zeta - 1 == QQbar(I * sqrt(3)))
check("h''(1) = 12, h(-1) = 8, f(-1) = 24", hp.derivative(2)(1) == 12 and hp(-1) == 8 and fp(-1) == 24)
rise = True
for name, (V, _) in census_poly.items():                 # V''(1) = -6 nabla_2, with nabla_2 from Regina's Conway polynomial
    signature = dict(line.split() for line in old["1"]["blocks"]["four signatures"].split("\n"))[name]
    code = tools["pd_of"](tools["link_of"](signature))
    a = tools["R"](tools["Knot"](code).alexander_polynomial().dict())
    a *= t ** (-(min(a.dict()) + max(a.dict())) // 2) * (1 if sum(a.dict().values()) == 1 else -1)
    nabla = sum(int(c) * int(e)**2 for e, c in a.dict().items()) // 2
    rise &= sum(int(c) * int(e) * (int(e) - 1) for e, c in V.dict().items()) == -6 * nabla
check("V''(1) = -6 nabla_2 for the four knots, with nabla_2 from the Alexander polynomial", rise)

# ---------------------------------------------------------------- the text

print("--- paper.tex")
paper = HERE / "paper.tex"
text = paper.read_text()
pattern = re.compile(r"(% ?BEGIN GENERATED ([^\n]*)\n)(.*?)(% ?END GENERATED \2(?=\n))", re.S)
used = set()


def bare(body):
    return body.replace("\\begin{verbatim}\n", "").replace("\n\\end{verbatim}", "").strip("\n")


# Without the tables these blocks cannot be computed, or the script has read their contents from the paper itself.
not_computed = {}
if CENSUS:
    not_computed |= dict.fromkeys(("counts", "four signatures", "pd 16nh_0186985", "pd 18nh_00594480"), CENSUS)
if RECORDED:
    not_computed |= dict.fromkeys(("table_census", "sigs_small_homfly", "table_rule_h"), RECORDED)
if TANGLES:
    not_computed["sigs_rule_j"] = TANGLES
if KNOTS:
    not_computed["outside signatures"] = KNOTS


def fill(match):
    name = match.group(2)
    used.add(name)
    if name in not_computed:
        skip_table(f"block '{name}' of paper.tex is what this script computes", not_computed[name])
        return match.group(0)
    body = blocks.get(name)
    if body is None:
        check(f"block '{name}' can be computed", False)
        return match.group(0)
    if name.startswith(("pd ", "four signatures")) and "\\begin{verbatim}" not in body:
        body = verbatim([body])
    if "--write" in sys.argv:
        return match.group(1) + body + "\n" + match.group(4)
    check(f"block '{name}' of paper.tex is what this script computes", bare(match.group(3)) == bare(body))
    return match.group(0)


new = pattern.sub(fill, text)
if "--write" in sys.argv:
    paper.write_text(new)
    text = new
    print("blocks written")
unused = sorted(set(blocks) - used)
check(f"every computed block is used, except the signatures of the knots printed by code: {unused}",
      unused == ([] if CENSUS else ["signature 16nh_0186985", "signature 18nh_00594480"]))
prose = re.sub(r"\s+", " ", pattern.sub("", text))


def printed(phrase):
    check(f"printed in the text: {phrase}", phrase in prose)


words = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six"}
n17, n26, n89, n93 = [shared[k] for k in ("17nh_1956596", "19nh_026709103", "19nh_089725130", "19nh_093843735")]


def references(numbers):
    return listed([f"${n}$" for n in numbers])


printed(f"The polynomial $1-5\\,t\\,f\\,\\theta$ of \\texttt{{17nh\\_1956596}} belongs also to the knots {references(n17)} of the table")
printed(f"that of \\texttt{{19nh\\_093843735}} to the knots {references(n93)}")
printed(f"that of \\texttt{{19nh\\_089725130}} to the knot ${n89[0]}$")
check("one knot of the table has the polynomial of 19nh_089725130, none has that of 19nh_026709103", len(n89) == 1 and n26 == [])
printed("In all $\\knotsOutside+4$ cases $V-1$ is divisible by $5f$, and the determinant is $\\pm1$ modulo $120$")
check("exactly two knots of the table have no second factor theta, one from test (b) and one from several crossings",
      [k["kind"] for k in without] == ["tangle", "several"])
printed(f"for the glued knots for {listed([f'${m}$' for m in new_facts['angles']])} in Table~\\ref{{tab:compare}}")
printed("For the glued knots for $10$, $15$ and $25$ the SnapPea kernel reported a hyperbolic structure in a single run")
left = [m for m in version_f.glued_knots.TABLE if m not in new_facts["by_regina"]]
printed(f"and also by Regina for all moduli in the table except {listed([f'${m}$' for m in left])}")
degree = new_facts["degree"]
printed(f"the highest power of $z$ in $P_M$ is $z^{{{degree}}}$")
printed(f"is that of $P_K-1$ plus ${degree - 2}n$: the degree in $z$ of $P_M-1$ is ${degree}$")
printed(f"does not hold for the knots {references([k['number'] for k in without])}")
kinds = {k: sum(o["kind"] == k for o in outside) for k in rank}
check("18 knots for 5 from rows and 62 from tangles, as in the prose", (kinds["row"], kinds["tangle"], kinds["several"]) == (18, 62, 9))
single = []                                          # knots of the second part that come from one row of crossings
for k in outside:
    p, q = pair(k["how"]) if k["kind"] == "tangle" else (2, 3)
    if abs(p) == 1 or q == 1:
        against = None if SEEDS else opposite(twist_family.decode(census_signature[k["seed"]])[0], int(k["crossing"]), q == 1)
        single.append((k["number"], k["how"], against))
print("facts: rows in the second part", single)
if SEEDS:
    skip_table("each of these rows has an even number of crossings or strands in the same direction, so test (a) does not cover it", SEEDS)
else:
    check("each of these rows has an even number of crossings or strands in the same direction, so test (a) does not cover it",
          all(max(map(abs, pair(how))) % 2 == 0 or not against for _, how, against in single))
printed(f"In the second part ${len(single)}$ entries are rows")
shared_homfly = sorted(sorted(k["number"] for k in members) for members in clashes)
printed("These are the knots " + "; ".join(listed([f"${n}$" for n in group]) for group in shared_homfly))
check("the clashes are five pairs and one group of four, so 81 polynomials belong to the 89 knots",
      sorted(map(len, shared_homfly)) == [2, 2, 2, 2, 2, 4] and polynomials == 81)
by_number = {k["number"]: k for k in outside}
several_from = {k["seed"]: k["number"] for k in outside if k["kind"] == "several"}
printed(f"the knot ${several_from['19nh_120058680']}$, which had been found before by replacing three crossings")
printed(f"The knot ${several_from['18nh_04806813']}$ comes from a further search")
equal_volume = [g for g in shared_homfly if len({round(by_number[n]["volume"], 5) for n in g}) == 1]
seeds_of = [[by_number[n]["seed"] for n in g] for g in equal_volume]
check("in every group with equal volumes each two knots are joined by one mutation",
      mutant_pairs == {frozenset((x, y)) for g in seeds_of for i, x in enumerate(g) for y in g[i + 1:]} and len(equal_volume) == 3)
groups_text = [listed([f"${n}$" for n in g]) for g in equal_volume]
printed("Each two of the knots " + groups_text[0] + ", the knots " + groups_text[1] + ", and the knots " + groups_text[2])

# The runs behind test (b): every part of every run must have its end line, and the numbers of knots must add up.
end_line = re.compile(r"^(\d+) knots, \d+ crossings, (\d+) lines written, .* 0 families too wide", re.M)


def ends(paths):
    paths = sorted(paths)
    found = [end_line.findall(path.read_text()) for path in paths]
    assert all(len(one) == 1 for one in found), [str(q) for q, one in zip(paths, found) if len(one) != 1]
    return len(found), sum(int(one[0][0]) for one in found), sum(int(one[0][1]) for one in found)


def lines_in(name):
    with open(WORK / name, "rb") as file:
        return sum(1 for _ in file)


# Numbers of knots in the census lists, read from the logs of the computation of the Jones polynomials.
jones_log = (WORK / "knot-tables/moduli/rust_17to19.log").read_text()
read = [int(n) for n in re.findall(r"done: (\d+) knots read", jones_log)]
if SCAN:
    skip_table("two programs read the same lists of knots with 17 to 19 crossings", SCAN)
else:
    regina_log = (WORK / "knot-tables/scan_mod5_17to19.log").read_text()
    check(f"two programs read the same lists of knots with 17 to 19 crossings: {read}",
          len(read) == 6 and all(f": {n} knots in" in regina_log for n in read))
satellites, (list17, list18, list19) = sorted(read)[:3], sorted(read)[3:]
(list16,) = [int(n) for n in re.findall(r"done: (\d+) knots, 0 hits modulo 5", (WORK / "knot-tables/scan_mod5_upto16.log").read_text())]
starting = ("knot-tables/twist/anchored/seeds_all_upto16.csv", "knot-tables/census/seeds_17n.csv")
if missing(*starting):
    skip("the starting lists of test (b) with at most 17 crossings have these lengths", missing(*starting))
else:
    check("the starting lists of test (b) with at most 17 crossings have these lengths",
          lines_in(starting[0]) == list16 and lines_in(starting[1]) == list17)
list17alternating = None if missing("knot-tables/census/seeds_17a.csv") else lines_in("knot-tables/census/seeds_17a.csv")

raw = WORK / "check-outputs"
parts, knots17, lines17 = ends(raw.glob("all_tangles_raw_upto17_C4_part*.log"))
if list17alternating is None:
    skip("test (b), all knots with at most 17 crossings: the numbers of knots add up", ["knot-tables/census/seeds_17a.csv"])
else:
    check(f"test (b), all knots with at most 17 crossings: {parts} parts, {knots17} knots, {lines17} lines",
          parts == 3 and knots17 == list16 + list17 + list17alternating)

# 18 crossings. The first runs over the lists 00 and 01 were cut off by their time limit, so their three logs have no end
# line; every hit is written to the disk at once, so their hits are not lost. The run knots18-rest read the rest of these two lists, given in its own file, and the lists 02 to 10.
def names_in(path):
    with gzip.open(path, "rt") as file:
        return [line.split(",", 1)[0] for line in file]


lists18 = [f"deploy-lengths/parts18/knots18-{n:02d}.csv.gz" for n in range(11)] + ["knot-tables/tangle-all/rest_of_knots18-00_and_01.csv.gz"]
if missing(*lists18):
    for text_ in ("test (b), list 00 of the knots with 18 crossings: no knot is left out",
                  "test (b), list 01 of the knots with 18 crossings: no knot is left out",
                  "the file with the rest of the two lists has no other knots",
                  "test (b), knots with 18 crossings: the runs cover the census lists"):
        skip(text_, ["the lists of names of the knots with 18 crossings"])
    parts, knots18, lines18 = ends(raw.glob("all_tangles_raw_knots18-rest_C4_part*.log"))
else:
    total18, tails, begins = 0, [], []
    for number_ in range(11):
        names = names_in(WORK / f"deploy-lengths/parts18/knots18-{number_:02d}.csv.gz")
        total18 += len(names)
        if number_ < 2:
            logs = sorted(raw.glob(f"all_tangles_raw_knots18-{number_:02d}_C4_part*.log"))
            if number_ == 0:
                rest = names_in(WORK / "knot-tables/tangle-all/rest_of_knots18-00_and_01.csv.gz")
            begin = names.index(rest[sum(tails)])        # the rest of this list begins here
            tail = len(names) - begin
            same = names[begin:] == rest[sum(tails):sum(tails) + tail]
            tails.append(tail)
            begins.append(begin)
            done = []
            for k_, log in enumerate(logs):              # the knots were dealt out in turn to the parts
                progress = re.findall(r"progress: (\d+) knots read, the last one (\S+)", log.read_text())
                assert not end_line.findall(log.read_text())
                position = (int(progress[-1][0]) - 1) * len(logs) + k_
                same &= names[position] == progress[-1][1]
                done.append(position)
            check(f"test (b), list {number_:02d} of the knots with 18 crossings: the {len(logs)} logs without an end line reach the places "
                  f"{done}, and the later run starts at the place {begin}, so no knot is left out", same and begin <= min(done))
    check(f"the file with the rest of the two lists has {len(rest)} knots and nothing else", sum(tails) == len(rest))
    del names, rest
    parts, knots18, lines18 = ends(raw.glob("all_tangles_raw_knots18-rest_C4_part*.log"))
    first_places = total18 - knots18
    check(f"test (b), knots with 18 crossings: the last run has {parts} parts with end lines and {knots18} knots; with the {first_places} knots "
          f"before the places where it started these are the {total18} knots of the census lists", parts == 12 and total18 == list18
          and first_places == sum(begins))
parts, knots19, lines19 = ends(raw.glob("all_tangles_raw_knots19-[AB]_C4_part*.log"))
check(f"test (b), non-alternating knots with 19 crossings: {parts} parts, {knots19} knots, {lines19} lines",
      parts == 30 and knots19 == list19 and lines19 == sum(lines_in(path) for path in raw.glob("all_tangles_raw_knots19-[AB]_C4_part*.csv")))
moduli = {line.split(",")[2] for path in (WORK / "check-outputs").glob("all_tangles_raw_*_C4_part*.csv") for line in open(path)}
check(f"test (b): the hit lines of all runs are for the moduli {moduli}, none for 7", moduli == {"5"})
parts, knots_alt, lines_alt = ends((WORK / "found/tangles-2026-12-24").glob("*/logs/*-alt-*.log"))
check(f"test (b), alternating knots with 17 to 19 crossings: {parts} parts, {knots_alt} knots, {lines_alt} lines",
      parts == 28 and lines_alt == 0)
tested, BURTON = list16 + list17 + list18 + list19 + knots_alt, 352152252       # the second number is the size of the census in Burton's paper
check(f"the {tested} knots of test (b) are the census without the {sum(satellites)} satellite knots and the 2 torus knots with 17 to 19 crossings",
      tested == BURTON - sum(satellites) - 2)
printed(f"hyperbolic knots, together with ${satellites[0]}$, ${satellites[1]}$ and ${satellites[2]}$ satellite knots")
if not HITS:
    sorted_hits = json.loads((WORK / "check-outputs/all_tangles_by_complement_upto19_2026-12-25.json").read_text())["lines"]
    hit_shapes = {line[6] for line in sorted_hits}
    listed_shapes = {k["shape"]: k["kind"] for k in outside}
    check(f"the {len(sorted_hits)} tangles found by test (b) give 85 knots: the four census knots, 18 from rows, 62 from tangles and one of the others",
          len(hit_shapes) == 85 and set(census_shape.values()) <= hit_shapes
          and sorted(listed_shapes[x] for x in hit_shapes - set(census_shape.values())) == ["row"] * 18 + ["several"] + ["tangle"] * 62)
    row_hits = json.loads((WORK / "check-outputs/all_lengths_hits_by_complement_2026-12-25.json").read_text())
    check("the hits of test (a) are 24 knots: the four census knots, 18 for 5 and two for 6",
          {x[6] for x in row_hits if x[1] == 5} == set(census_shape.values()) | {s for s, kind in listed_shapes.items() if kind == "row"}
          and len({x[6] for x in row_hits if x[1] == 6}) == 2 and {x[1] for x in row_hits} == {5, 6})
else:
    skip_table("the hits of test (b) are 85 knots: the four census knots, 18 from rows, 62 from tangles and one of the others", HITS)
    skip_table("the hits of test (a) are 24 knots: the four census knots, 18 for 5 and two for 6", HITS)
for n in (list16, list17, list18, list19, BURTON, knots_alt, tested, 300870655, 81671, 38224169928, 1220457172800, 18890,
          125150295360, 9565936, 4781216, 118097, 16626):
    printed(f"{n:,}".replace(",", "{,}"))
for name in ("A_triples_17to19", "B_quads_17to19", "C_quads3_upto16"):
    last_line = re.findall(r"(\d+) seeds, (\d+) twisted knots", (WORK / "knot-tables/twist" / f"{name}.log").read_text())[-1]
    for n in last_line:
        printed(f"{int(n):,}".replace(",", "{,}"))
check("no trace of the old notation for 1 - t + t^2 or of citations between the drafts",
      not re.search(r"\\,s\b|PaperOne|PaperTwo|Paper1|companion", text))
mentioned = set(re.findall(r"\\(?:eq)?ref\{([^}]*)\}", text))
labels = re.findall(r"\\label\{([^}]*)\}", text)
check("every reference has a label, and no label is used twice", mentioned <= set(labels) and len(labels) == len(set(labels)))
cited = {k.strip() for group in re.findall(r"\\cite(?:\[(?:[^][]|\{[^}]*\})*\])?\{([^}]*)\}", text) for k in group.split(",")}
entries = re.findall(r"\\bibitem\{([^}]*)\}", text)
check(f"every citation has an entry and every entry is cited: {sorted(cited ^ set(entries))}",
      cited == set(entries) and len(entries) == len(set(entries)))

inherited = sum(old[n]["good"] for n in "123")
print(f"\n{inherited} checks passed in the three old scripts, {PASSED} in this one; {len(FAILURES)} failures "
      f"({time.time() - START:.0f} seconds)")
skipped_before = sum(old[n].get("skipped", 0) for n in "123")
if SKIPPED or skipped_before:
    print(f"{skipped_before} checks of the three old scripts and {len(SKIPPED)} of this one were SKIPPED for missing files")
for line in FAILURES:
    print("   FAILED:", line)
sys.exit(1 if FAILURES else 0)
