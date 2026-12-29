"""Test of Theorem 1.4 on the pairs written by generate_pairs.py.

For each pair (L, L') the program checks that d is the same and looks for a unit +-A^(2j) with
V(L') - unit * V(L) in J_6 (and, for information, in J_(d+1)).
V is given by jones_near_minus_one.rs as A^r * sum q_j y^j with y = A^4 + 1.
Usage: python3 check_pairs.py out_pairs.txt
"""
import sys, re, collections
MM = 12
def v3(c):
    if c == 0: return 99
    v = 0
    while c % 3 == 0: c //= 3; v += 1
    return v
def times_A2(r, p):
    r += 2
    if r >= 4:
        p = [(p[j - 1] if j else 0) - p[j] for j in range(MM)]; r -= 4
    return r, p
def in_J(p, m):
    return all(j + 2 * v3(c) >= m for j, c in enumerate(p[:m]))
recs = {}
order = []
for l in open(sys.argv[1]):
    m = re.match(r"(\S+) type=B(\d+) len=(\d+) comps=(\d+) d=(\d+) nu=(\d+) r=(-?\d+) q=\[(.*?)\] .* level=(\d+)", l)
    name = m.group(1)
    recs[name] = (int(m.group(5)), int(m.group(7)), [int(x) for x in m.group(8).split(",")], int(m.group(9)), int(m.group(4)))
    order.append(name)
stat = collections.Counter(); bad = []
for name in order:
    if "__" not in name: continue
    base, tag = name.split("__")
    kind = "par" if tag.startswith("par") else "anti"
    d, r, q, lev, comps = recs[base]
    d2, r2, q2, lev2, comps2 = recs[name]
    if d < 5: continue
    key = (d, kind)
    stat[key, "pairs"] += 1
    if lev < d: stat[key, "pairs where L has level < d"] += 1
    if d2 != d: bad.append(("d changes", name, d, d2)); continue
    if comps2 != comps: stat[key, "number of components changes"] += 1
    found6 = False; foundd = False
    rr, pp = r, list(q)
    for j in range(216):
        if rr == r2:
            for sgn in (1, -1):
                diff = [a - sgn * b for a, b in zip(q2, pp)]
                if in_J(diff, 6): found6 = True
                if in_J(diff, d + 1): foundd = True
        if foundd: break
        rr, pp = times_A2(rr, pp)
    if not found6: bad.append(("Theorem 1.4 fails", name, d, lev, lev2))
    if not foundd: stat[key, "not equal modulo J_(d+1)"] += 1
    if (lev < d) != (lev2 < d): stat[key, "membership in J_d changes"] += 1
    if lev != lev2: stat[key, "level changes"] += 1
for k in sorted(stat): print(k, stat[k])
print("failures:", len(bad))
for b in bad[:20]: print("  ", b)
