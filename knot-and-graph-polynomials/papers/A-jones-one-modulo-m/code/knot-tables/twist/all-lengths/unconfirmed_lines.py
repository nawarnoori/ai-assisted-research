# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""List the all-lengths hit lines that the diagram builder does not confirm.

    sage -python /work/twist/all-lengths/unconfirmed_lines.py HITS.csv    (SageMath image)

For each hit line `name,crossing,j,m,...` it builds the knot with that crossing replaced
by a row of 2j - 1 crossings, in both directions the builder offers, computes the Jones
polynomial with Regina and prints, for lines where neither direction has V = 1 modulo m,
what each direction gave. classify_hits.py leaves such lines out without saying so.
"""
import csv, sys
sys.path.insert(0, "/work/pylib"); sys.path.insert(0, "/work")
import regina
from build_twisted import twisted_crossings, planar_diagram_code, jones_by_regina
signatures = {row[0]: row[1] for row in csv.reader(open("/work/twist/all-lengths/hit_seeds.csv"))}
total = bad = 0
for row in csv.reader(open(sys.argv[1])):
    name, crossing, j, m = row[0], int(row[1]), row[2], int(row[3])
    if j == "every":
        continue
    total += 1
    notes = []; confirmed = False
    for direction in (0, 1):
        code = planar_diagram_code(twisted_crossings(signatures[name], [(crossing, direction, 2 * int(j) - 1)]))
        if code is None:
            notes.append("direction %d: not a knot" % direction); continue
        jones = {e: c for e, c in jones_by_regina(regina.Link.fromPD(code)).items() if c}
        minus = dict(jones); minus[0] = minus.get(0, 0) - 1
        if not any(minus.values()):
            notes.append("direction %d: V = 1 exactly" % direction)
        elif any(c % m for c in minus.values()):
            notes.append("direction %d: V - 1 not divisible by %d (%d crossings drawn)" % (direction, m, len(code)))
        else:
            confirmed = True
    if not confirmed:
        bad += 1
        print(",".join(row[:5]), "|", "; ".join(notes), flush=True)
print(total, "lines read,", bad, "not confirmed")
