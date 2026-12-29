"""compares the numbers of sets X found by the package (all rules) with the search without rules, and collects the largest b by rank and size of the smaller class;
then the recursion of Corollary 9.27 for b gives the bounds which Theorem 9.35(2) needs for ranks 10 to 12"""
import re, sys, collections, os
S = os.path.dirname(os.path.abspath(__file__)) + "/"; best = {}; F = [0, 1]
while len(F) < 20: F.append(F[-1] + F[-2])
for r in range(2, 9):
    num = collections.Counter()
    for line in open(f"{S}R19_package_r{r}.txt"):
        w = line.split()
        if w[0] == "T": n, m = int(w[1]), int(w[2]); num[n, m] += int(w[3]); best[r, n] = max(best.get((r, n), 0), int(w[5]))
    own = {}; name = {2: "r2-5", 3: "r2-5", 4: "r2-5", 5: "r2-5"}.get(r, f"r{r}")
    if os.path.exists(f"{S}R19_rules_{name}.txt"):
        for line in open(f"{S}R19_rules_{name}.txt"):
            q = re.match(rf"R={r} n=(\d+): .*by \|X\|: \[(.*)\]", line)
            if q and int(q[1]) < 2 * r:
                for a, b in re.findall(r"\((\d+), (\d+)\)", q[2]): own[int(q[1]), int(a)] = int(b)
    print("rank", r, "sets by (n,|X|) equal to the search without rules:", dict(num) == own, sum(num.values()), "largest b", max(best.get((r, n), 0) for n in range(r, 2 * r)), "F", F[r + 1])
m = {}
def M(r, s):
    if s <= 0 or r <= 0: return 1
    if (r, s) in m: return m[r, s]
    if r == 1: v = 1
    elif r <= 8: v = max([M(r - 1, s)] + [best.get((r, n), 0) for n in range(r, min(s, 2 * r - 1) + 1)])
    else:
        v = max(M(r - 1, s), M(r, s - 1), M(r - 1, s - 2) + M(r - 2, s - 3), 2 * M(r - 1, s - 3))
        if s > 2 * r - 1: v = M(r, 2 * r - 1)
        v = min(v, F[r + 1] if (r, s) in proved else v, given.get((r, s), 10**9))
    m[r, s] = v; return v
given = {(9, 16): 42, (10, 18): 68, (11, 20): 110}; proved = set()
for r in range(2, 9): print("largest b for rank <=", r, "by size of the smaller class s = 2..:", [M(r, s) for s in range(2, 2 * r)])
print("m(5,8), m(6,10), m(7,12), m(8,14) =", M(5, 8), M(6, 10), M(7, 12), M(8, 14))
print("m(9,15) <=", M(9, 15), "; m(10,16) <=", M(10, 16), "; m(10,17) <=", M(10, 17), "; m(11,19) <=", M(11, 19), " (paper: 37, -, 63, 105)")
print("with the lists for (9,16), (10,18), (11,20):  2m(9,16) =", 2 * M(9, 16), "<= 89;  2m(10,18) =", 2 * max(M(10, 17), 68), "<= 144;  2m(11,20) =", 2 * max(M(11, 19), 110), "<= 233")
