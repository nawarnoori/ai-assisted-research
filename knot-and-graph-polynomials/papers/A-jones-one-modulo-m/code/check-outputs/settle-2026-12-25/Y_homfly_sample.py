# Paper A uses this for a referee's recount of the counts of HOMFLY m-trivial knots. How to run it: see README.md of the paper folder.
"""Referee Y: cross-check of Y_homfly_census.txt (HOMFLY-PT by Regina) with SageMath's own HOMFLY-PT routine,
on every knot whose largest modulus for P is 3 or more, and on random samples of 150 knots with modulus 2 and 150 with modulus 1.
Regina is used here only to turn the Dowker-Thistlethwaite code into a planar diagram code."""
import sys, re, random
sys.path.insert(0, "/work/knot-tables/pylib")
import regina
from sage.all import Link, gcd, ZZ
rows = [l.split() for l in open("/out/Y_homfly_census.txt")]
random.seed(20261225)
chosen = [r for r in rows if int(r[5]) >= 3] + random.sample([r for r in rows if r[5] == "2"], 150) + random.sample([r for r in rows if r[5] == "1"], 150)
bad = 0
for r in chosen:
    L = regina.Link.fromDT(r[3])
    pd = [[int(x) for x in re.findall(r"\d+", c)] for c in re.findall(r"[\[(]([^\[\]()]*)[\])]", L.pd())]
    assert len(pd) == len(r[3])
    P = Link(pd).homfly_polynomial("a", "z", normalization="vz") - 1
    g = gcd([ZZ(c) for c in P.coefficients()]) if P != 0 else 0
    if int(g) != int(r[5]): bad += 1; print("DIFFERENT", r, g)
print(f"{len(chosen)} knots compared ({sum(1 for r in chosen if int(r[5]) >= 3)} with modulus 3 or more), {bad} differences")
