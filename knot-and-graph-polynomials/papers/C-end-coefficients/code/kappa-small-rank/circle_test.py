# Used for: Proposition prop:values, ranks 3 and 4 (third and fourth program).
# Build and run: sage -python FILE.
"""Stage 2: which candidate graphs from rank_search.py are circle graphs?
Test (de Fraysseix 1984, Proposition 6, as stated and proved in Brijder-Traldi, arXiv 1504.04299,
Proposition 49): a bipartite graph with classes X, Y and biadjacency matrix A is a circle graph exactly
when the binary matroid represented by [I | A] is planar, i.e. graphic and cographic (Whitney).

Usage (SageMath): sage -python circle_test.py r CANDFILE OUTFILE [workers]
Output lines: |f| f X Y circle(0/1).
"""
import sys
from multiprocessing import Pool
from sage.all import matrix, GF, identity_matrix, block_matrix, Matroid

r, cand, out = int(sys.argv[1]), sys.argv[2], sys.argv[3]
workers = int(sys.argv[4]) if len(sys.argv) > 4 else 1
V = list(range(1, 1 << r)); n = len(V)

def is_circle(X, Y):
    xs = [V[i] for i in range(n) if X >> i & 1]; ys = [V[j] for j in range(n) if Y >> j & 1]
    A = matrix(GF(2), len(xs), len(ys), [bin(x & y).count("1") & 1 for x in xs for y in ys])
    M = Matroid(matrix=block_matrix([[identity_matrix(GF(2), len(xs)), A]]), field=GF(2))
    return int(M.is_graphic() and M.dual().is_graphic())

def work(line):
    a, f, X, Y = map(int, line.split())
    return f"{a} {f} {X} {Y} {is_circle(X, Y)}\n"

if __name__ == "__main__":
    lines = open(cand).read().split("\n"); lines = [l for l in lines if l.strip()]
    with Pool(workers) as p, open(out, "w") as fh:
        for res in p.imap(work, lines, chunksize=200):
            fh.write(res)
