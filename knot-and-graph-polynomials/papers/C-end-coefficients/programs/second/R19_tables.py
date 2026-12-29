"""Result 9 on LinkInfo (prime links, 2 to 11 crossings) and KnotInfo (prime knots up to 13 crossings), brackets computed here from the PD codes;
then all connected sums with at most 16 crossings, by multiplying ends."""
import csv, re, sys, collections
from R19_lib import *
csv.field_size_limit(10**9)
d = "knot-tables/download/knotinfo/database_knotinfo/csv_data/"
first = lambda c, m: (c + m - 3) // 3
second = lambda c: (c - 2) // 2
bound = lambda c, m: min(first(c, m), second(c))
prime = {}                       # name -> (c, mu, d, larger, smaller)
def add(name, c, mu, pd, alt):
    if not pd: return
    assert len(pd) == c, name
    if components(pd) != mu: print("component mismatch", name)
    span, hi, lo, B = ends(pd)
    assert abs(sum(B.values())) == 2 ** (mu - 1)
    a, b = sorted((abs(hi), abs(lo)))
    if alt == "Y": assert span == c and a == b == 1, name
    prime[name] = (c, mu, c - span, b, a)
def parse(s): x = [int(y) for y in re.findall(r"\d+", s)]; return [tuple(x[i:i + 4]) for i in range(0, len(x), 4)]
rows = csv.DictReader(open(d + "linkinfo_data_complete.csv"), delimiter="|"); next(rows)
seen = set(); n = 0
for r in rows:
    n += 1; nm = r["name"].split("{")[0]
    if nm in seen: continue
    seen.add(nm); add(nm, int(r["crossing_number"]), int(r["components"]), parse(r["pd_notation_vector"]), r["alternating"][:1])
L = len(prime); print("LinkInfo rows", n, "; links up to orientation", L, "; crossings", min(v[0] for v in prime.values()), "to", max(v[0] for v in prime.values()))
rows = csv.DictReader(open(d + "knotinfo_data_complete.csv"), delimiter="|"); next(rows)
for r in rows:
    if r["pd_notation"]: add(r["name"], int(r["crossing_number"]), 1, parse(r["pd_notation"]), r["alternating"][:1])
print("KnotInfo knots", len(prime) - L, "; crossings up to", max(v[0] for k, v in prime.items() if v[1] == 1))
print("non-alternating links with more than one component and at most 7 crossings:", {k: v for k, v in prime.items() if v[1] > 1 and v[0] <= 7 and v[2] > 0})
def report(items, title):
    tab = collections.defaultdict(lambda: [0, 0, None]); viol = 0
    for name, (c, mu, dd, e, s) in items:
        if dd != 2: continue
        t = tab[mu, c]; t[0] += 1
        if e > t[1]: t[1], t[2] = e, name
        viol += e > bound(c, mu) or s != 1
    print(title); print("  mu  c  number  largest e  first bound  second bound  example")
    for (mu, c), (k, e, ex) in sorted(tab.items()):
        print(f"  {mu:2d} {c:2d} {k:7d} {e:6d} {first(c,mu):10d} {second(c):12d}      {ex}  {'ATTAINED' if e == bound(c, mu) else ''}{' first bound is smaller' if first(c,mu)<second(c) else ''}")
    print("  links with d = 2:", sum(t[0] for t in tab.values()), " exceptions to the bound:", viol); return viol
v = report(prime.items(), "PRIME LINKS WITH d = 2")
# connected sums: types (c, mu, d, larger, smaller) with both possible arrangements of the ends
types = collections.defaultdict(str)
for k, x in prime.items():
    if x[2] <= 2: types[x] = types[x] or k
sums = {}; layer = dict(types)
for _ in range(8):
    new = {}
    for (c, m, dd, e, s), nm in layer.items():
        for (c2, m2, d2, e2, s2), n2 in types.items():
            if c + c2 <= 16 and dd + d2 <= 2:
                for p in ((e * e2, s * s2), (e * s2, s * e2)): new.setdefault((c + c2, m + m2 - 1, dd + d2, max(p), min(p)), nm + "#" + n2)
    new = {k: x for k, x in new.items() if k not in sums}
    if not new: break
    sums.update(new); layer = new
v += report([(n, k) for k, n in sums.items()], "TYPES (c, mu, d, ends) OF COMPOSITE LINKS WITH AT MOST 16 CROSSINGS (each type counted once)")
print("TOTAL EXCEPTIONS", v)
print("Split union of a knot with d = 3 and an unknot has c - span V = 2; is the bound then exceeded?")
for name, (c, mu, dd, e, s) in sorted(prime.items(), key=lambda x: x[1]):
    if dd == 3 and e > bound(c, mu + 1): print("   ", name, "c", c, "components", mu, "ends", e, s, "bound for", mu + 1, "components:", bound(c, mu + 1)); break
w = [(n, x) for n, x in prime.items() if x[2] == 3 and x[3] > bound(x[0], x[1] + 1)]; print("    number of such prime links:", len(w))
