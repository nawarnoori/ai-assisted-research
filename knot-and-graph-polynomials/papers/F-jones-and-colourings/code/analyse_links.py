"""Tests of Theorem 1.1, Corollary 1.2 and Proposition 5.2 on the output of jones_near_minus_one.rs.

Usage: python3 analyse_links.py out_file [out_file ...]
The q_j are the coefficients of V in powers of y = (t + 1)/t. They differ from the c_j of the paper by a
change of basis that is triangular with +-1 on the diagonal, so the level, k, and the statements
"3^e divides c_1" for e <= d are the same in both bases.
"""
import sys, re, collections

def v3(c):
    if c == 0:
        return 99
    v = 0
    while c % 3 == 0:
        c //= 3; v += 1
    return v

tot = collections.Counter()
by_d = collections.defaultdict(collections.Counter)
gap = collections.Counter()          # v3(c_1) - d for c_1 != 0, d >= 2
fails = []
names = set()
for fn in sys.argv[1:]:
    for line in open(fn):
        m = re.match(r"(\S+) type=(\S+) len=(\d+) comps=(\d+) d=(-?\d+) nu=(-?\d+) r=(-?\d+) q=\[(.*?)\] v3=\[(.*?)\] level=(\d+) k=(-?\d+)", line)
        if not m:
            fails.append(("unreadable", fn, line[:80])); continue
        name, ty, ln, comps, d, nu = m.group(1), m.group(2), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6))
        q = [int(x) for x in m.group(8).split(",")]
        level, k = int(m.group(10)), int(m.group(11))
        key = (ty, tuple(q), d, nu, comps, ln)
        tot["links"] += 1
        if key in names:
            tot["repeated (same type, length, polynomial start)"] += 1
        names.add(key)
        D = by_d[d]
        D["links"] += 1
        D["determinant 0" if nu > 0 else "determinant not 0"] += 1
        if comps >= 4: D["4 or more components"] += 1
        if comps == 1: D["knots"] += 1
        # (F1) 3^d divides c_0, and c_0 = 0 when the first Betti number is positive
        if v3(q[0]) < d: fails.append(("F1", name, d, q[:3]))
        if nu > 0 and q[0] != 0: fails.append(("c0 not 0 with nu > 0", name, nu, q[:3]))
        if nu >= 3 and q[1] != 0: fails.append(("c1 not 0 with nu >= 3", name, nu, q[:3]))
        if nu >= 3: tot["links with first Betti number >= 3 (c_1 = 0 expected)"] += 1
        if nu == 2 and q[1] != 0: tot["first Betti number 2 and c_1 not 0"] += 1
        if nu == 1 and q[1] != 0: tot["first Betti number 1 and c_1 not 0"] += 1
        # Theorem 1.1
        if d >= 2:
            if v3(q[1]) < d - 2: fails.append(("3^(d-2) divides c_1", name, d, q[:3]))
            if v3(q[1]) < d - 1: fails.append(("Theorem 1.1", name, d, q[:3]))
            if q[1] != 0:
                D["c_1 not 0"] += 1
                if v3(q[1]) == d - 1: D["v3(c_1) = d - 1 exactly"] += 1
                gap[(d, v3(q[1]) - d)] += 1
        if d >= 4 and level < 4: fails.append(("V not in J_4 with d >= 4", name, d, level))
        if d >= 5 and level < 5: fails.append(("V not in J_5 with d >= 5", name, d, level))
        if level < d: D["level < d"] += 1
        if k < d and k >= 0: D["k < d"] += 1
        D["smallest level"] = min(D.get("smallest level", 999), level)
        # Proposition 5.2 for d >= 5
        if d >= 5:
            a = (v3(q[4]) >= 1, v3(q[2]) >= 2, level >= 5, k >= 5 or k < 0)
            if len(set(a)) != 1: fails.append(("Proposition 5.2 equivalence", name, d, q[:6]))
            if v3(q[3]) < 1 or (q[2] - 3 * q[4]) % 9 != 0: fails.append(("Proposition 5.2 congruences", name, d, q[:6]))
print("links read:", tot["links"])
for kk, vv in sorted(tot.items()):
    if kk != "links": print("  ", kk, ":", vv)
for d in sorted(by_d):
    print("d = %d:" % d, ", ".join("%s: %d" % (a, b) for a, b in sorted(by_d[d].items())))
print("v3(c_1) - d, for links with d >= 2 and c_1 not 0, as (d, difference): count")
print("  ", ", ".join("%s: %d" % (a, b) for a, b in sorted(gap.items())))
print("failures:", len(fails))
for f in fails[:40]: print("  ", f)
