# Used for: Proposition prop:fans and Remark rem:golden.
# Build and run: see README.md of the folder code.
"""Referee's own check of what report D18 says about the "fans", as far as it bears on Remark A.4 of paper C.
A fan: the tree is a path with one more leaf at each inner point (N leaves in all, numbered around the tree), H is the
cycle through the leaves in this order together with all further chords from one leaf, the apex.  With a leaves before
the apex and b after it, D18 states: rho = a + b, f = (-1)^(a+b) ab + chi(a) chi(b), and neither (P) nor (R) of
Remark A.4 holds exactly when a, b >= 4.  The functions come from X_c_exception.py; no code of D18 is used.
Usage: python3 X_c_fans.py NMIN NMAX"""
import sys, os
from itertools import combinations
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "X_c_exception.py")).read().split("\ntree = ")[0])
def fan(N, j):
    # path 0 .. N-1 (its two ends are the leaves l_0 and l_(N-1)), and the leaf N-1+i at the inner point i, 1 <= i <= N-2
    leaf = [0] + [N - 1 + i for i in range(1, N - 1)] + [N - 1]
    tree = [(i, i + 1) for i in range(N - 1)] + [(i, N - 1 + i) for i in range(1, N - 1)]
    H = [(leaf[i], leaf[(i + 1) % N]) for i in range(N)] + [(leaf[j], leaf[k]) for k in range(N) if k != j and (k - j) % N not in (1, N - 1)]
    return 2 * N - 2, tree, H
def chi(n): return (1, -1, 0)[(n - 1) % 3]
def good_step(adj):
    two = [v for v in adj if len(adj[v]) == 2]
    if any(b in adj[a] for a, b in combinations(two, 2)): return "P"
    rho = rho_adj(adj)
    for v in two:
        for p, q in (sorted(adj[v]), sorted(adj[v], reverse=True)):
            for g in (minus(adj, adj[q] | {q}), minus(adj, adj[p] | {p, q})):
                r = reduce_(g)
                if r is None or rho_adj(without_single_edges(r)) <= rho - 2 or f_adj(r) == 0: return "R"
    return None
lo, hi = int(sys.argv[1]), int(sys.argv[2]); wrong = 0
for N in range(lo, hi + 1):
    for j in range(1, N - 1):
        a, b = j, N - 1 - j
        npoints, tree, H = fan(N, j); rows, ny = picture(npoints, tree, H); adj = graph(rows, ny)
        f, rho = f_of(rows, ny), rank2(rows); step = good_step(adj)
        formula = (-1) ** (a + b) * a * b + chi(a) * chi(b)
        ok = (rho == a + b and f == formula and reduce_(adj) is not None and len(reduce_(adj)) == len(adj) and (step is None) == (a >= 4 and b >= 4))
        wrong += not ok
        print(f"N = {N}, a = {a}, b = {b}: {len(rows)} + {ny} vertices, rho = {rho}, f = {f}, formula {formula}, reduced {len(reduce_(adj)) == len(adj)}, step {step}{'' if ok else '   DIFFERENT FROM D18'}")
print("differences from the statements of D18:", wrong)
