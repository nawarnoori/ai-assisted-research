# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""Tables of the end coefficients of V against d = crossing number - span V.

    python3 ends_table.py FILE.ends     (written by census_statistics.rs)

For each d and crossing number n: number of non-alternating prime knots, largest value of
the smaller end coefficient, largest value of the larger one, with an example."""
import sys, collections
T = collections.defaultdict(lambda: [0, (0, ""), (0, "")])
for l in open(sys.argv[1]):
    n, d, x, y, c, ex = l.split(); n, d, x, y, c = map(int, (n, d, x, y, c))
    r = T[d, n]; r[0] += c; r[1] = max(r[1], (x, ex)); r[2] = max(r[2], (y, ex))
for d in sorted({k[0] for k in T}):
    print("d = %d, knots in all: %d" % (d, sum(T[k][0] for k in T if k[0] == d)))
    print("   crossings n          ", *["%3d" % n for (e, n) in sorted(T) if e == d])
    print("   largest smaller end  ", *["%3d" % T[k][1][0] for k in sorted(T) if k[0] == d])
    print("   largest larger end   ", *["%3d" % T[k][2][0] for k in sorted(T) if k[0] == d])
    n = max(k[1] for k in T if k[0] == d)
    print("   examples at n = %d: %s (smaller), %s (larger)" % (n, T[d, n][1][1], T[d, n][2][1]))
