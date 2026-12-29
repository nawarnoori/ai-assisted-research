# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
# Bounds for m_h(r; p, q) (largest b for rank at most r, one class at most p, the other at most q) from the computed lists for ranks up to 8,
# with Proposition prop:sizes for b. Then: what is needed at rank 9 for rho = 10, at rank 10 for rho = 11 and at rank 11 for rho = 12.
import re, sys
from functools import lru_cache
P = sys.argv[1]
L = {}                                     # (r, n, m) -> largest b in L(r)
for l in open(P + '/code/homology/D11_full_ranks2to7_and_8.txt'):
    if l.startswith('sizes'):
        t = l.split(); r, n, m = map(int, t[1:4]); b = int(t[t.index('largest_b') + 1]); L[r, n, m] = max(b, L.get((r, n, m), 0))
known = {2, 3, 4, 5, 6, 7, 8}
def read(path, r, sizes):
    for l in open(path):
        t = l.split()
        if len(t) == 13 and t[0].isdigit() and int(t[0]) in sizes: L[r, int(t[0]), int(t[1])] = int(t[4])
F = [0, 1]
while len(F) < 20: F.append(F[-1] + F[-2])
def listed(r, n, m):                       # a pair of sizes without a graph must be missing on purpose: every list has some pair for the size n
    assert any(k[:2] == (r, n) for k in L) or r <= 8, (r, n, m); return L.get((r, n, m), 0)
def solver(have9, have10):
    @lru_cache(None)
    def g(r, n, m):                        # bound for b over L(r) with classes n <= m
        if n < r or m > 2 * r - 1: return 0
        if r <= 8 or (r == 9 and n in have9) or (r == 10 and n in have10): return listed(r, n, m)
        return max(M(r - 2, n - 3, m - 3) + M(r - 1, n - 2, m - 2), min(2 * M(r - 1, n - 3, m - 2), 2 * M(r - 1, n - 2, m - 3)))
    @lru_cache(None)
    def M(r, p, q):
        p, q = min(p, q), max(p, q)
        if p < 0 : return 0
        if r <= 1: return 1
        return max([M(r - 1, p, q)] + [g(r, n, m) for n in range(r, p + 1) for m in range(n, q + 1)])
    return g, M
big = 99
g, M = solver(set(), set()); need = (F[11]) // 2
print('stored m_h(r,s):', {(r, s): M(r, s, big) for r, s in [(5, 8), (6, 10), (7, 12), (7, 13), (8, 11), (8, 12), (8, 13), (8, 14), (8, 15)]})
print('rho=10: F_11 =', F[11], 'needs m_h(9,16) <=', need, '; class pairs of rank 9 with a bound above', need, ':', [(n, m, g(9, n, m)) for n in range(9, 17) for m in range(n, 18) if g(9, n, m) > need])
print('  the bound for m_h(9,16) without a list of rank 9 is', M(9, 16, big), 'so rho=10 would give b <=', 2 * M(9, 16, big))
read(P + '/code/homology-ranks-9-10/rank9/merge.txt', 9, {16})
g, M = solver({16}, set()); need = F[12] // 2
print('rho=10 with the list for smaller class 16: m_h(9,16) <=', M(9, 16, big), ', kappa_h(10) <=', max(F[10] + F[9], 2 * M(9, 16, big)))
def kap(M10): return M10
def rho11(have9):
    read(P + '/code/homology-ranks-9-10/rank9/merge.txt', 9, have9); g, M = solver(have9, set())
    print('rho=11: F_12 =', F[12], 'needs m_h(10,18) <=', F[12] // 2, 'with rank 9 lists for', sorted(have9), ': pairs of rank 10 above:', [(n, m, g(10, n, m)) for n in range(10, 19) for m in range(n, 20) if g(10, n, m) > F[12] // 2], '; m_h(10,17) <=', M(10, 17, big))
rho11({16}); rho11(set(range(9, 18)))
read(P + '/code/homology-ranks-9-10/rank10-size18/merge.txt', 10, {18}); g, M = solver(set(range(9, 18)), {18}); need = F[13] // 2
print('rho=11: m_h(10,18) =', M(10, 18, big), ', kappa_h(11) <=', max(F[11] + F[10], 2 * M(10, 18, big)))
print('rho=12: F_13 =', F[13], 'needs m_h(11,20) <=', need, '; pairs of rank 11 above:', [(n, m, g(11, n, m)) for n in range(11, 21) for m in range(n, 22) if g(11, n, m) > need], '; m_h(11,19) <=', M(11, 19, big), '; m_h(10,17) <=', M(10, 17, big))
