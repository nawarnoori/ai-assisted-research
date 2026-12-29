# Used for: Proposition prop:values, rank 7, program B.
# Build and run: see README.md of the folder code.
"""Checks data/graphs_R.txt and the numbering of the parts without code from kappa-seven-A.
1. The listed graphs are connected, have at most 3n-6 edges and pairwise different cut spaces (by an invariant);
   completeness of the list is not decided here: N_second.cpp does not use the list at all.
2. The number of parts is computed again from orbits of cuts, and the result files must hold each number once.
Command: python3 N_parts.py R [RESULT FILES]"""
import sys, itertools, re
from collections import Counter, defaultdict
R = int(sys.argv[1]); n = R + 1
pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
idx = {}
for i, (a, b) in enumerate(pairs): idx[a, b] = idx[b, a] = i
listed = [int(x) for x in open(f"../kappa-seven-A/data/graphs_{R}.txt")]
def edges(g): return [pairs[i] for i in range(len(pairs)) if g >> i & 1]
def connected(g):
    c = 1
    while True:
        o = c
        for a, b in edges(g):
            if (c >> a | c >> b) & 1: c |= 1 << a | 1 << b
        if c == o: return c == (1 << n) - 1
def invariant(g):
    """Cut sizes seen from every edge and every pair of edges: unchanged when edges are renamed and the cut space is kept."""
    e = edges(g); cuts = [sum(1 << i for i, (a, b) in enumerate(e) if (s >> a ^ s >> b) & 1) for s in range(1, 1 << R)]
    size = [bin(c).count("1") for c in cuts]; col = [0] * len(e)
    for _ in range(3):
        cc = [hash((size[k], tuple(sorted(col[i] for i in range(len(e)) if c >> i & 1)))) for k, c in enumerate(cuts)]
        col = [hash((col[i], tuple(sorted(cc[k] for k, c in enumerate(cuts) if c >> i & 1)))) for i in range(len(e))]
    pairc = sorted(hash((min(col[i], col[j]), max(col[i], col[j]), tuple(sorted(cc[k] for k, c in enumerate(cuts) if c >> i & 1 and c >> j & 1)))) for i in range(len(e)) for j in range(i))
    return len(e), hash((tuple(sorted(cc)), tuple(sorted(col)), tuple(pairc)))
assert all(connected(g) and R <= bin(g).count("1") <= 3 * n - 6 for g in listed)
inv = Counter(invariant(g) for g in listed)
print(f"rank {R}: {len(listed)} listed graphs, {len(set(listed))} different, {len(inv)} different invariants of the cut space")
perms = list(itertools.permutations(range(n))); total = 0; maps = [[idx[p[a], p[b]] for a, b in pairs] for p in perms]
for g in listed:
    bits = [i for i in range(len(pairs)) if g >> i & 1]
    if len(bits) > R + 3: total += 1; continue
    s = set(bits); seen = set(); auts = [p for p, m in zip(perms, maps) if all(m[i] in s for i in bits)]
    full = (1 << n) - 1
    for c in range(1, 1 << R):
        if c in seen: continue
        total += 1
        for p in auts:
            t = sum(1 << p[a] for a in range(n) if c >> a & 1); seen.add(t if t < 1 << R else full ^ t)
print("number of parts:", total)
if sys.argv[2:]:
    num = Counter(int(l.split()[1]) for f in sys.argv[2:] for l in open(f) if l.startswith(f"rank{R} ") and l.endswith(" end\n"))
    lines = sum(1 for f in sys.argv[2:] for l in open(f))
    print(f"result files: {lines} lines, each part exactly once: {num == Counter(range(total))}")
