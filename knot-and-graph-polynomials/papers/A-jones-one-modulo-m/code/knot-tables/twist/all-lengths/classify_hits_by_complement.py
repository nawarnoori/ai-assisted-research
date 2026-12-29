# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Sort the hits of the all-lengths test (rows of crossings, moduli 5 to 13) again, by the canonical
signature of the knot complement and not only by HOMFLY-PT polynomial (see tangle-all/classify_by_complement.py).

    docker run --rm --network none --cpus=4 -v "$PWD":/work:ro sagemath/sagemath:latest \
        sage -python /work/twist/all-lengths/classify_hits_by_complement.py > OUTPUT.json
Input: twist/all-lengths/all_hits_current.csv and hit_seeds.csv.
"""
import csv
import json
import multiprocessing
import sys

sys.path[:0] = ["/work/pylib", "/work", "/work/tangle-all"]
import regina
from build_twisted import twisted_crossings, planar_diagram_code, jones_by_regina
from classify_by_complement import identity, simplified

signatures = {row[0]: row[1] for row in csv.reader(open("/work/twist/all-lengths/hit_seeds.csv"))}


def one(row):
    name, crossing, j, m = row[0], int(row[1]), row[2], int(row[3])
    out = []
    if j == "every":
        return [[",".join(row), m, "every"]]
    for direction in (0, 1):
        code = planar_diagram_code(twisted_crossings(signatures[name], [(crossing, direction, 2 * int(j) - 1)]))
        if code is None:
            continue
        link = regina.Link.fromPD(code)
        minus = {e: c for e, c in jones_by_regina(link).items() if c}
        minus[0] = minus.get(0, 0) - 1
        if any(c % m for c in minus.values()) or not any(minus.values()):
            continue
        link = simplified(link)
        out.append([f"{name}:{crossing}:{j}:{direction}", m, link.size(), link.knotSig(), *identity(link)])
    return out


if __name__ == "__main__":
    with multiprocessing.Pool(4) as pool:
        lists = pool.map(one, list(csv.reader(open("/work/twist/all-lengths/all_hits_current.csv"))), 2)
    json.dump([line for part in lists for line in part], sys.stdout, indent=0)
