# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Sort the tangle lines into knots by HOMFLY-PT polynomial AND by the knot complement.

regina_classify.py sorts by HOMFLY-PT polynomial only, and two different knots can share it (this
happens at 19 crossings). Here every line is drawn, its Jones polynomial is recomputed by Regina
(V - 1 divisible by 5 and V not 1), and the knot is identified by the isomorphism signature of the
canonical cell decomposition of its complement, found by the SnapPea kernel in Regina. Equal
signatures prove that the complements are homeomorphic, so the knots are equal up to mirror image
(Gordon and Luecke). That different signatures mean different knots rests on numerical computation.

    docker run --rm --network none --cpus=4 -v "$PWD":/work:ro -v "$PWD/../paper-A":/p:ro sagemath/sagemath:latest \
        sage -python /work/tangle-all/classify_by_complement.py DESCRIBED.csv SEEDS.csv PAPER.tex > OUTPUT.json

PAPER.tex is a version of the paper whose appendix lists the knots known before; its numbers are used as names.
"""
import csv
import json
import multiprocessing
import re
import sys

sys.path[:0] = ["/work/pylib", "/work", "/work/tangle-all"]
import regina
import tangles as T
from build_twisted import planar_diagram_code, jones_by_regina

GEOMETRIC = regina.SnapPeaTriangulation.Solution.Geometric


def simplified(link, tries=12):
    best = regina.Link(link)
    best.simplify()
    for _ in range(tries):
        other = regina.Link(link)
        other.simplify()
        if other.size() < best.size():
            best = other
    return best


def identity(link):
    """HOMFLY-PT up to mirror image, volume and the signature of the canonical decomposition."""
    other = regina.Link(link)
    other.reflect()
    homfly = min(str(link.homflyAZ()), str(other.homflyAZ()))
    for attempt in range(200):
        space = regina.SnapPeaTriangulation(link.complement())
        if attempt:
            space.randomise()
        if space.solutionType() != GEOMETRIC:
            continue
        volume = space.volume()
        shape = space.canonise()
        return homfly, round(volume, 5), regina.Triangulation3(shape).isoSig()
    return homfly, None, None


def one_line(job):
    row, signature = job
    crossings, _ = T.decode(signature)
    c = int(row["crossing"])
    if row["word"].startswith("opening"):
        built = T.opened(crossings, c, row["word"].split()[1])
    else:
        built = T.replaced(crossings, c, T.parse_word(row["word"]))
    link = regina.Link.fromPD(planar_diagram_code(built))
    minus = {e: a for e, a in jones_by_regina(link).items() if a}
    minus[0] = minus.get(0, 0) - 1
    good = link.countComponents() == 1 and any(minus.values()) and all(a % 5 == 0 for a in minus.values())
    link = simplified(link)
    return [f"{row['name']}:{c}:{row['word'].replace(' ', '')}", good, link.size(), link.knotSig(), *identity(link)]


def one_known(job):
    name, signature = job
    link = regina.Link.fromKnotSig(signature)
    return [name, link.size(), signature, *identity(link)]


if __name__ == "__main__":
    rows = list(csv.DictReader(open(sys.argv[1])))
    seeds = {r[0]: r[1] for r in csv.reader(open(sys.argv[2])) if len(r) >= 2}
    text = open(sys.argv[3]).read()
    known = []
    for block, pattern in (("outside signatures", r"^ ?(\d+) (\S+)$"), ("four signatures", r"^(1\S+) +(\S+)$")):
        body = re.search(rf"BEGIN GENERATED {block}\n(.*?)% ?END GENERATED", text, re.S).group(1)
        known += [(a, b) for a, b in re.findall(pattern, body, re.M)]
    with multiprocessing.Pool(4) as pool:
        known = pool.map(one_known, known, 1)
        lines = pool.map(one_line, [(r, seeds[r["name"]]) for r in rows], 4)
    json.dump({"known": known, "lines": lines}, sys.stdout, indent=0)
