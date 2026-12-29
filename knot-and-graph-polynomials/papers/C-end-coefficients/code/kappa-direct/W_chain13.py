# Used for: Theorem thm:twelve and Remark rem:thirteen (kappa(13) = 377), and the last row of Table tab:refined.
# Build and run: see README.md of the folder code. The method is explained in METHOD.md.
"""Upper bounds for kappa(r), r <= 13, from the 'sizes' lines of W_direct and nothing else that was computed.
Used statements of Paper C: Theorem thm:refined, Corollary cor:sizes, Lemma lem:list,
Theorem thm:size (at most 2r-1 vertices in a class), start values m(r,s) = 1 for s <= 2.
usage: W_chain13.py ladder|all FILE...   ladder: uses only the lists with a smaller class of exactly 2r-2 vertices."""
import sys
mode, files = sys.argv[1], sys.argv[2:]
d = {}                                     # d[r, n] = largest |f| in L(r) with smaller class n
for name in files:
    for line in open(name):
        w = line.split()
        if w and w[0] == "sizes":
            r, n, m, _, big = map(int, w[1:])
            d[r, n] = max(d.get((r, n), 0), big)
if mode == "ladder":
    d = {k: v for k, v in d.items() if k[1] == 2 * k[0] - 2}
F = [0, 1]
while len(F) < 30: F.append(F[-1] + F[-2])
K = {0: 1, 1: 1}
M = {}
def m(r, s):
    if r <= 1 or s <= 2: return 1
    if s >= 2 * r - 1: return K[r]
    return M[r, s]
for r in range(2, 14):
    K[r] = max(K[r - 1] + K[r - 2], 2 * m(r - 1, 2 * r - 4))
    src = []
    for s in range(3, 2 * r - 1):
        if s < r: top, how = 0, "-"            # L(r) has no graph with a class smaller than r
        elif (r, s) in d: top, how = d[r, s], "list"
        else: top, how = max(m(r - 1, s - 2) + m(r - 2, s - 3), 2 * m(r - 1, s - 3)), "Cor"
        M[r, s] = min(max(m(r - 1, s), m(r, s - 1), top), K[r])
        src.append(f"{s}:{M[r, s]}{'*' if how == 'list' else ''}")
    print(f"r={r} kappa<={K[r]} (F={F[r + 1]}, first term {K[r-1]+K[r-2]}, second {2*m(r-1,2*r-4)}) m(r,s) <= {' '.join(src)}")
assert all(K[r] == F[r + 1] for r in K if r) or print("NOT ENOUGH")
print("end")
