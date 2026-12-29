# Used for: Theorem thm:twelve and Remark rem:thirteen (kappa(13) = 377), and the last row of Table tab:refined.
# Build and run: see README.md of the folder code. The method is explained in METHOD.md.
"""Adds up the parts of W_queue.sh. Every part must be there once with a 'done' line, the trees of the parts must add up to all trees.
Run it after W_queue.sh in this folder. The recorded output is results/collect.txt; results/parts-summary.txt holds the lines of all parts except the graphs.
Writes W_out/totals.txt (lines 'sizes r n m sets largest') and compares with the stored logs of program E (and the package, rank 11, class 20)."""
import glob, re
from collections import defaultdict
P = "../"
tot, sec, parts = {}, defaultdict(float), defaultdict(list)
for f in glob.glob("W_out/parts/*.txt"):
    r, n, p, q = map(int, re.search(r"r(\d+)-n(\d+)-p(\d+)of(\d+)", f).groups()); trees = None
    for line in open(f):
        w = line.split()
        if w[0] == "sizes":
            k = (r, n, int(w[3])); a = tot.get(k, (0, 0)); tot[k] = (a[0] + int(w[4]), max(a[1], int(w[5])))
        if w[0] == "done": trees = (int(w[6]), int(w[8]), p, q)
    parts[r, n].append(trees)
    t = re.search(r"seconds (\S+)", open(f[:-3] + "time").read()); sec[r, n] += float(t[1]) if t else 0
ok = set()
for k, l in sorted(parts.items()):
    good = None not in l and len(l) == l[0][3] and sorted(t[2] for t in l) == list(range(l[0][3])) and sum(t[0] for t in l) == l[0][1]
    if good: ok.add(k)
    print(f"rank {k[0]} class {k[1]}: {len(l)} parts, {'COMPLETE' if good else 'NOT COMPLETE'}, {sec[k]/3600:.2f} core-hours")
print(f"total {sum(sec.values())/3600:.2f} core-hours")
with open("W_out/totals.txt", "w") as o:
    for k, v in sorted(tot.items()):
        if k[:2] in ok: print("sizes", *k, *v, file=o)
e = {}
for f in ("kappa-list-E/W_rank10_10to18.log", "kappa-list-E/W13_rank10_19.log"):
    for line in open(P + f):
        w = line.split()
        if w and w[0] == "sizes":
            k = tuple(map(int, w[1:4])); a = e.get(k, (0, 0)); e[k] = (a[0] + int(w[4]), max(a[1], int(w[6])))
e[11, 20, 20] = (294827564, 110); e[11, 20, 21] = (53344096, 89)      # homology-rank-11/results/package-run/merge.txt
for k in sorted(set(e) | set(tot)):
    if k[:2] in ok or k in e: print(*k, "ours", tot.get(k) if k[:2] in ok else "open", "stored", e.get(k, "none"), "" if k not in e or k[:2] not in ok else "SAME" if tot.get(k) == e[k] else "DIFFERENT")
