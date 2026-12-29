# Used for: program C: Proposition prop:values, Theorem thm:twelve, Theorem thm:betti.
# Build and run: see README.md of the folder code.
"""Check that every part is present once and complete, and add up the lines `sizes`.
usage: Q2_merge.py FOLDER RANK CAP PARTS MINF Y...      files rRANK-yY-pP.txt and .log made by Q2_run.sh"""
import sys, re, os, collections
folder, (R, cap, parts, minf, *ys) = sys.argv[1], map(int, sys.argv[2:])
bad = 0; best = {}; hits = collections.Counter(); names = set(os.listdir(folder))
for y in ys:
    for p in range(parts):
        n = f'r{R}-y{y}-p{p}'
        if n + '.txt' not in names: print('missing', n); bad += 1; continue
        lines = open(f'{folder}/{n}.txt').read().split('\n')
        if lines[-1] != '' or lines[-2] != f'end {R} {cap} {p} {parts} {y} {y} {minf}' or sum(l.startswith('end') for l in lines) != 1: print('wrong or cut off', n); bad += 1; continue
        log = open(f'{folder}/{n}.log').read(); m = re.search(rf'rank {R}, {y} edges in T, (\d+) trees.*part {p} of {parts}:', log)
        if not m: print('log incomplete', n); bad += 1
        for a, b, h, f in re.findall(rf'^sizes {R} (\d+) (\d+) hits (\d+) largest (\d+)$', log, re.M):
            k = int(a), int(b); hits[k] += int(h); best[k] = max(best.get(k, 0), int(f))
for (a, b), f in sorted(best.items()): print(R, a, b, f)
print(f'# rank {R}, smaller class {ys}, {parts} parts each: hits {sum(hits.values())};', 'COMPLETE' if not bad else f'NOT COMPLETE, {bad} problems')
