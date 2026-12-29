# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Exact proof that the knots which share a HOMFLY-PT polynomial are different (also up to mirror image).

For every HOMFLY-PT polynomial that belongs to several knots of classify_by_complement.py's output, the
finite coverings of the knot complement with few sheets are listed by Regina, and the first homology
groups of these coverings are compared. This is integer arithmetic: if the lists differ, the knot groups
are not isomorphic, so the knots are different.
It also computes the Jones polynomial of the lines whose tangle is an opening with the Python bracket of
tangles.py, because describe.py leaves these lines to Regina alone.

    docker run --rm --network none --cpus=4 -v "$PWD":/work:ro -v "$PWD/../check-outputs":/c:ro sagemath/sagemath:latest \
        sage -python /work/tangle-all/tell_apart_by_covers.py /c/BY_COMPLEMENT.json /c/DESCRIBED.csv /work/tangle-all/seeds_for_hits.csv
"""
import collections
import csv
import json
import multiprocessing
import sys

sys.path[:0] = ["/work/pylib", "/work", "/work/tangle-all"]
import regina
import tangles as T


def covers(job):
    signature, sheets = job
    space = regina.Link.fromKnotSig(signature).complement()
    space.intelligentSimplify()
    group = space.group()
    group.intelligentSimplify()
    found = collections.Counter()
    group.enumerateCovers(sheets, lambda cover: found.update([str(cover.abelianisation())]))
    return sorted(found.items())


if __name__ == "__main__":
    data = json.load(open(sys.argv[1]))
    knots = {}
    for name, size, signature, homfly, volume, shape in data["known"]:
        knots.setdefault(shape, [homfly, volume, name, size, signature])
    for name, good, size, signature, homfly, volume, shape in data["lines"]:
        knots.setdefault(shape, [homfly, volume, name, size, signature])
        if size < knots[shape][3]:
            knots[shape][3:] = [size, signature]
    groups = collections.defaultdict(list)
    for homfly, *rest in knots.values():
        groups[homfly].append(rest)
    print(len(knots), "different canonical signatures,", len(groups), "HOMFLY-PT polynomials up to mirror image")
    with multiprocessing.Pool(4) as pool:
        for members in groups.values():
            if len(members) == 1:
                continue
            print("shared HOMFLY-PT polynomial:", [(m[1], m[0]) for m in members], flush=True)
            parts = [members]
            for sheets in range(2, 9):
                lists = pool.map(covers, [(m[3], sheets) for m in members], 1)
                for m, one in zip(members, lists):
                    m.append(str(one))
                parts = len({str(m[4:]) for m in members})
                print("  ", sheets, "sheets:", [sum(n for _, n in one) for one in lists], "coverings;", parts, "of", len(members), "knots told apart", flush=True)
                if parts == len(members):
                    break
            print("   ALL DIFFERENT" if parts == len(members) else "   NOT ALL TOLD APART", flush=True)
    seeds = {r[0]: r[1] for r in csv.reader(open(sys.argv[3])) if len(r) >= 2}
    total = good = 0
    for row in csv.DictReader(open(sys.argv[2])):
        if row["word"].startswith("opening"):
            total += 1
            v = T.jones(T.opened(T.decode(seeds[row["name"]])[0], int(row["crossing"]), row["word"].split()[1]))
            v[0] = v.get(0, 0) - 1
            good += any(v.values()) and all(a % 5 == 0 for a in v.values())
    print("openings:", total, "lines,", good, "confirmed by the Python bracket (V = 1 modulo 5, V not 1)")
