# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Add the knots found on the 19-crossing knots to tangle-all/new_knots_all_tangles.csv, and write the
signatures of the nine knots made by replacing several crossings to twist/all-lengths/twisted_knots.csv.
Run once, from knot-tables: python3 tangle-all/update_registry.py
Input: the two outputs of classify_by_complement.py and classify_hits_by_complement.py of 25 December, and the
registry as it was before (new_knots_all_tangles_before_2026-12-25.csv)."""
import collections
import json
import re

data = json.load(open("../check-outputs/all_tangles_by_complement_upto19_2026-12-25.json"))
rows = {x[6] for x in json.load(open("../check-outputs/all_lengths_hits_by_complement_2026-12-25.json")) if x[1] == 5}
row_lines = {x[0].rsplit(":", 2)[0]: x[6] for x in json.load(open("../check-outputs/all_lengths_hits_by_complement_2026-12-25.json"))}
known = {k[5]: k for k in data["known"]}
groups = collections.defaultdict(list)
for line in data["lines"]:
    groups[line[6]].append(line)


def size_of(source):
    name, _, word = source.split(":")
    return int(name[:2]) - 1 + sum(abs(int(n)) for n in re.findall(r"-?\d+", word)), source


out = []
for text in open("tangle-all/new_knots_all_tangles_before_2026-12-25.csv"):
    if text.startswith("#"):
        continue
    f = text.strip().split(",")
    shape = next(s for s, lines in groups.items() if any(x[0] == f[3] for x in lines))
    assert known[shape][2] == f[2]
    best = min(groups[shape], key=lambda x: x[2])
    if best[2] < int(f[1]):
        print("smaller drawing for", f[3], f[1], "->", best[2])
        f[0], f[1], f[2], f[4] = f"{best[5]:.5f}", str(best[2]), best[3], "Solution.Geometric"
    out.append(f + ["tangle", "18 crossings"])
fresh = []
for shape, lines in groups.items():
    if shape in known:
        continue
    best = min(lines, key=lambda x: (x[2], x[0]))
    names = [x[0] for x in lines]
    kind = "row" if shape in rows else "tangle"
    if kind == "row":
        names = [n for n in names if row_lines.get(n.rsplit(":", 1)[0]) == shape and re.fullmatch(r"[hv]-?\d+", n.split(":")[2])]
    source = min(names, key=size_of)
    run = "18 crossings but missed on 24 December" if any(n.startswith("18nh") for n in names) else "19 crossings"
    fresh.append([f"{best[5]:.5f}", str(best[2]), best[3], source, "Solution.Geometric", kind, run])
fresh.sort(key=lambda f: (int(f[1]), float(f[0])))
with open("tangle-all/new_knots_all_tangles.csv", "w") as file:
    file.write("""# Knots with Jones polynomial 1 modulo 5 found by the all-tangles program and not in the tables or in
# twist/all-lengths/new_knots_registry.csv. Columns: volume, crossings of smallest drawing, signature,
# source (knot:crossing:tangle), SnapPea solution type, kind (row: also a hit of the all-lengths row test;
# tangle: not), run that gave it. The first ten were written on 24 December 2026 from
# check-outputs/all_tangles_classified_upto18_2026-12-24.txt, the others on 25 December 2026 from
# check-outputs/all_tangles_by_complement_upto19_2026-12-25.json by tangle-all/update_registry.py. Some of them share
# HOMFLY-PT polynomial and even volume with another knot; check-outputs/knots_for_5_told_apart_by_covers_2026-12-25.txt
# proves that they are different.
""")
    file.writelines(",".join(f) + "\n" for f in out + fresh)
print(len(out), "old and", len(fresh), "new;", sum(f[5] == "row" for f in fresh), "of the new ones from rows")
with open("twist/all-lengths/twisted_knots.csv", "w") as file:
    text = open("../paper-A/paper-before-19-crossings.tex").read()
    table = re.search(r"BEGIN GENERATED outside table\n(.*?)%END", text, re.S).group(1)
    names = dict(re.findall(r"^(\d+) & \\texttt\{(.*?)\} &  & ", table, re.M))
    for number, name in names.items():
        k = next(k for k in data["known"] if k[0] == number)
        file.write(f"{name.replace(chr(92), '')},{k[4]:.5f},{k[1]},{k[2]}\n")
