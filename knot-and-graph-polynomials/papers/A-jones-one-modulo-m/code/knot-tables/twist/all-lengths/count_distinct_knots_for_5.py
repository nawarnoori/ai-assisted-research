# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Counts how many different knots with Jones polynomial 1 modulo 5 are known outside the tables.
# Three sources: the nine knots found by twisting several crossings (twisted_knots.csv), the registry of
# the all-lengths test (new_knots_registry.csv) and the registry of the all-tangles program
# (tangle-all/new_knots_all_tangles.csv). Until 24 December knots were told apart by the HOMFLY-PT polynomial
# only (count_distinct_knots_for_5_before_2026-12-25.py). That merged different knots, so knots are now
# compared by the canonical signature of the complement: equal signatures prove that two knots are equal up to
# mirror image. The proof that knots with the same HOMFLY-PT polynomial are different is made by
# tangle-all/tell_apart_by_covers.py.
# Usage, from knot-tables: docker run --rm --network none --cpus=4 -v "$PWD":/work:ro sagemath/sagemath:latest \
#                              sage -python /work/twist/all-lengths/count_distinct_knots_for_5.py
import collections
import multiprocessing
import sys
sys.path[:0] = ["/work/pylib", "/work", "/work/tangle-all"]
import regina
from build_twisted import jones_by_regina
from classify_by_complement import identity

HERE = "/work/twist/all-lengths/"


def examine(job):
    name, sig = job
    link = regina.Link.fromKnotSig(sig)
    minus = {e: c for e, c in jones_by_regina(link).items() if c}
    minus[0] = minus.get(0, 0) - 1
    divisible = [m for m in (5, 6) if all(c % m == 0 for c in minus.values()) and any(minus.values())]
    homfly, volume, shape = identity(link)
    return name, divisible, link.size(), homfly, volume, shape


if __name__ == "__main__":
    knots = []
    for line in open(HERE + "twisted_knots.csv"):
        f = line.strip().split(",")
        knots.append(("several crossings of " + f[0], f[3]))
    for line in open(HERE + "new_knots_registry.csv"):
        f = line.strip().split(",")
        knots.append(("row, " + f[2], f[5]))      # the sixth field is the smallest drawing
    for line in open("/work/tangle-all/new_knots_all_tangles.csv"):
        if not line.startswith("#"):
            f = line.strip().split(",")
            knots.append((f[5] + ", " + f[3], f[2]))
    tables = {}
    for line in open(HERE + "hit_seeds.csv"):
        f = line.strip().split(",")
        if f[0] in ("17nh_1956596", "19nh_093843735", "19nh_089725130", "19nh_026709103"):
            tables[examine((f[0], f[1]))[5]] = f[0]
    assert len(tables) == 4 and None not in tables
    with multiprocessing.Pool(4) as pool:
        results = pool.map(examine, knots, 1)
    shapes, homflys, sizes = collections.defaultdict(list), collections.defaultdict(set), collections.Counter()
    for name, divisible, size, homfly, volume, shape in results:
        assert shape is not None, name
        if 5 not in divisible:
            print("not a knot for 5 (so not counted):", name, "| divisible by 6:", 6 in divisible)
            continue
        if shape in tables:
            print("in the tables (so not counted):", name, tables[shape])
            continue
        if shape not in shapes:
            sizes[size] += 1
        shapes[shape].append(name)
        homflys[homfly].add(shape)
    print("lines read:", len(results))
    for names in shapes.values():
        if len(names) > 1:
            print("   the same knot listed twice:", names)
    print("different HOMFLY-PT polynomials up to mirror image:", len(homflys))
    for members in homflys.values():
        if len(members) > 1:
            print("   different knots with the same HOMFLY-PT polynomial:", [shapes[s][0] for s in members])
    print("by crossings of the smallest drawing found:", sorted(sizes.items()))
    print("different knots for 5 outside the tables:", len(shapes))
