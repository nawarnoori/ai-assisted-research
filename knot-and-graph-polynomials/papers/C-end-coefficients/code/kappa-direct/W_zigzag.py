# Used for: Theorem thm:twelve and Remark rem:thirteen (kappa(13) = 377), and the last row of Table tab:refined.
# Build and run: see README.md of the folder code. The method is explained in METHOD.md.
"""Lower bound kappa(r) >= F_(r+1): two zigzag triangulations of a polygon with r+1 corners, the corners of the second between those of the first.
All pairs of a zigzag and a rotated or reflected zigzag are tried; rank and f are computed with the routines of W_lists.py (copied by exec)."""
src = open(__file__.replace("W_zigzag", "W_lists")).read().split("t, cls =")[0]; exec(src)
F = [0, 1]
while len(F) < 30: F.append(F[-1] + F[-2])
for r in range(2, 15):
    k = r + 1; order = [0]
    for i in range(1, k): order.append((order[-1] + (i if i % 2 else -i)) % k)
    P = {frozenset((order[i], order[i + j])) for j in (1, 2) for i in range(k - j)}      # zigzag path and its triangles: 2k-3 chords
    P = [tuple(sorted(p)) for p in P]; best = (0,)
    for refl in (1, -1):
        for s in range(k):
            Q = [tuple(sorted((refl * a + s) % k for a in p)) for p in P]                # corner j of Q lies between corners j and j+1 of P
            cross = lambda p, q: (p[0] <= q[0] < p[1]) != (p[0] <= q[1] < p[1])
            rows = [sum(1 << j for j, p in enumerate(P) if cross(p, q)) for q in Q]
            if all(rows): best = max(best, (f_cover(rows, len(P)), rank(rows), len(P), len(Q)))
    print(f"r={r}: |f|={best[0]} rank={best[1]} classes {best[2]},{best[3]} F_(r+1)={F[r+1]} {'ok' if best[0]==F[r+1] and best[1]==r else 'BAD'}", flush=True)
