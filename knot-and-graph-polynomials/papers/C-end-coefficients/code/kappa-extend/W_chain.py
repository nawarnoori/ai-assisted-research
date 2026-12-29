# Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
# Build and run: see README.md of the folder code.
"""Bounds of Corollary 2 for m(r,s), from the table of program E (S_gen) for rank 8 and 9 and the lists of ranks 2 to 7; written without Q2_upper.py.
usage: W_chain.py TABLE    TABLE: lines "rank x y largest"."""
import sys
T = {}
for l in open(sys.argv[1]):
    r, x, y, f = map(int, l.split()[:4]); T[r, x, y] = max(f, T.get((r, x, y), 0))
def M(r, p, q): return max([1] + [f for (k, x, y), f in T.items() if k <= r and (x <= p and y <= q or x <= q and y <= p)])
print('m(9,s):', {s: M(9, s, 17) for s in range(9, 18)}, ' m(8,s):', {s: M(8, s, 15) for s in range(8, 16)})
def cor(a, m9): # rank 10, smaller class exactly a: (bound for graphs that are not apart, bound for apart graphs)
    return max(M(8, a - 3, b - 3) + M(9, a - 2, b - 2) for b in range(a, 20)), max(2 * min(M(9, a - 3, b - 2), M(9, a - 2, b - 3)) for b in range(a, 20))
m10 = {9: M(9, 9, 17)}
for a in range(10, 20): n, p = cor(a, None); m10[a] = max(m10[a - 1], M(9, a, 17), n, p); print(f'rank 10, smaller class {a}: not apart <= {n}, apart <= {p}; so m(10,{a}) <= {m10[a]}')
m10[17] = max(m10[16], 58); m10[18] = 72                      # after the extension runs with t = 59 and t = 73
print('with m(10,17) <= 58 and m(10,18) <= 72:')
prev = 89
for a in range(11, 21):
    n = M(9, a - 3, 18) + min(m10.get(a - 2, m10[9]), 89); p = 2 * m10.get(a - 3, m10[9]); prev = max(prev, n if a < 20 else 0, p); print(f'rank 11, smaller class {a}: not apart <= {n}, apart <= {p}', '' if a < 20 else '(not apart: extension run with t = 117)', f'-> {prev}')
