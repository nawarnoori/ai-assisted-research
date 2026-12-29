# Used for: Section 2, the comparison with known bounds for f (after the definition of f).
# Build and run: python3 decycling.py ../kappa-extend/lists/M[2-6].txt > decycling.txt
"""Referee's test of how the known bound |I(G; -1)| <= 2^phi(G) (phi = least number of vertices whose removal
leaves a forest; Levit and Mandrescu, and Engstrom for the total Betti number) compares with the bounds of the
paper in terms of the rank rho.  For every graph of the complete lists L(2), ..., L(6) it computes phi by trying
all vertex sets in the order of their size.  Usage: python3 decycling.py LIST ..."""
import sys, itertools, collections
def forest(n, edges, gone):
    parent = list(range(n))
    def find(a):
        while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for a, b in edges:
        if a in gone or b in gone: continue
        ra, rb = find(a), find(b)
        if ra == rb: return False
        parent[ra] = rb
    return True
def phi(n, edges):
    for k in range(n):
        for D in itertools.combinations(range(n), k):
            if forest(n, edges, set(D)): return k
def rank2(rows):
    rows = list(rows); r = 0
    for i in range(len(rows)):
        if not rows[i]: continue
        p = rows[i] & -rows[i]; r += 1
        for j in range(i + 1, len(rows)):
            if rows[j] & p: rows[j] ^= rows[i]
    return r
for name in sys.argv[1:]:
    table = collections.Counter(); worst = None
    for line in open(name):
        v = list(map(int, line.split())); rows = v[4:]; nx = len(rows); ny = max(r.bit_length() for r in rows)
        edges = [(i, nx + j) for i in range(nx) for j in range(ny) if rows[i] >> j & 1]
        rho = rank2(rows); p = phi(nx + ny, edges); table[(rho, p - (rho - 1))] += 1
        if abs(v[3]) > 2 ** p: print("BOUND OF THE LITERATURE VIOLATED?", line)
    print(name.split("/")[-1], ": (rho, phi - (rho - 1)) -> number of graphs:", dict(sorted(table.items())))
