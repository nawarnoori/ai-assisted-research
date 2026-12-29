# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Confirm the tangles found by tangle-all with Regina and sort them into knots by HOMFLY-PT
polynomial (up to mirror image), never by Jones polynomial alone.

Runs inside the SageMath image (which has Regina in /work/pylib), from knot-tables:
    docker run --rm --cpus=1 -v "$PWD":/work sagemath/sagemath:latest \
        sage -python /work/tangle-all/regina_classify.py DESCRIBED.csv SEEDS.csv > ../check-outputs/all_tangles_classified_NAME.txt

DESCRIBED.csv is written by describe.py (one line per tangle); SEEDS.csv has name,knot_sig
for every knot named there. The container cannot write into the project folder, so
everything goes to standard output.

For each line the knot is drawn from scratch (tangles.replaced, then build_twisted's
planar_diagram_code), Regina computes its Jones polynomial, and the line is kept only if
V is 1 modulo p and V is not exactly 1 (a line whose V is t^j modulo p with j not 0 is
reported but not grouped). Kept knots are grouped by HOMFLY-PT polynomial up to mirror
image and each group is compared with the four table knots for 5 and with the knots of
twist/all-lengths/new_knots_registry.csv.
"""
import csv
import sys

sys.path.insert(0, "/work/pylib")
sys.path.insert(0, "/work")
sys.path.insert(0, "/work/tangle-all")
import regina
import tangles as T
from build_twisted import planar_diagram_code, jones_by_regina

csv.field_size_limit(10 ** 7)
TABLE = {"17nh_1956596": "rabcdefgahijklhmndckjnopeblimqgfpoqNOwUYc-l14-p"}


def mirror(link):
    m = regina.Link(link)
    m.reflect()
    return m


def key(link):
    return min(str(link.homflyAZ()), str(mirror(link).homflyAZ()))


def main():
    described = list(csv.DictReader(open(sys.argv[1])))
    seeds = {r[0]: r[1] for r in csv.reader(open(sys.argv[2])) if len(r) >= 2}
    known = {}
    for row in csv.reader(open("/work/twist/all-lengths/hit_seeds.csv")):
        if row[0] in ("17nh_1956596", "19nh_093843735", "19nh_089725130", "19nh_026709103"):
            known[key(regina.Link.fromKnotSig(row[1]))] = "table knot " + row[0]
    for row in csv.reader(open("/work/twist/all-lengths/new_knots_registry.csv")):
        if len(row) > 3:
            k = key(regina.Link.fromKnotSig(row[3]))
            known.setdefault(k, "registry knot, volume " + row[1] + ", first from " + row[2])
    groups, odd, failures = {}, [], 0
    for row in described:
        name, crossing, p = row["name"], int(row["crossing"]), int(row["p"])
        crossings, _ = T.decode(seeds[name])
        if row["word"].startswith("opening"):
            # The tangle is one of the two openings (no crossing): drop the crossing.
            built = T.opened(crossings, crossing, row["word"].split()[1])
        else:
            built = T.replaced(crossings, crossing, T.parse_word(row["word"]))
        code = planar_diagram_code(built)
        if code is None:
            print("FAILED (not a single knot):", ",".join(row.values()))
            failures += 1
            continue
        link = regina.Link.fromPD(code)
        jones = {e: c for e, c in jones_by_regina(link).items() if c}
        minus = dict(jones)
        minus[0] = minus.get(0, 0) - 1
        if not any(minus.values()):
            continue
        if any(c % p for c in minus.values()):
            reduced = {e: c % p for e, c in jones.items() if c % p}
            if len(reduced) == 1:
                odd.append((row, sorted(jones.items())))
            else:
                print("FAILED (Regina: V is not a single term modulo p):", ",".join(row.values()))
                failures += 1
            continue
        link.intelligentSimplify()
        k = (p, key(link))
        group = groups.setdefault(k, {"lines": [], "best": None, "jones": sorted(jones.items())})
        group["lines"].append("%s:%d:%s" % (name, crossing, row["word"].replace(" ", "")))
        if group["best"] is None or link.size() < group["best"].size():
            group["best"] = regina.Link(link)
    print(len(described), "tangle lines;", sum(len(g["lines"]) for g in groups.values()), "confirmed with V = 1 modulo p and V not 1;",
          len(groups), "different knots by HOMFLY-PT polynomial up to mirror image;", len(odd), "with V = t^j modulo p, j not 0;", failures, "failures")
    for (p, k), group in sorted(groups.items(), key=lambda item: (item[0][0], item[1]["best"].size())):
        best = group["best"]
        tri = regina.SnapPeaTriangulation(best.complement())
        label = known.get(k, "NOT KNOWN BEFORE") if p == 5 else "KNOT FOR %d" % p
        print()
        print("p = %d: %s; smallest drawing %d crossings; volume %.5f (%s)" % (p, label, best.size(), tri.volume(), tri.solutionType()))
        print("   signature", best.knotSig())
        print("   Jones", [c for e, c in group["jones"]], "lowest power", group["jones"][0][0])
        print("   from", len(group["lines"]), "lines:", " ".join(group["lines"][:12]), flush=True)
    for row, jones in odd:
        print("V = t^j modulo p:", ",".join(row.values()), jones)


if __name__ == "__main__":
    main()
