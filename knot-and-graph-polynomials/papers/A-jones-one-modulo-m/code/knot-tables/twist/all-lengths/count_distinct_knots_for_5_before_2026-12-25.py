# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
# Counts how many different knots with Jones polynomial 1 modulo 5 are known outside the tables.
# Three sources: the nine knots found by twisting several crossings (their coefficient lists are
# typed in from results-draft.md, Result 6), the registry of the all-lengths test, and the
# registry of the all-tangles program (tangle-all/new_knots_all_tangles.csv). Two knots with different Jones polynomials (also after taking
# the mirror image) are different knots; registry and all-tangles knots that share a Jones
# polynomial are told apart by the HOMFLY-PT polynomial.
import sys
sys.path.insert(0, "/work/pylib")
import regina

def strip(c):
    while c and c[0] == 0: c = c[1:]
    while c and c[-1] == 0: c = c[:-1]
    return tuple(c)

def key(c):                      # the coefficient list or its reverse (mirror image), whichever is smaller
    c = strip(list(c)); return min(c, c[::-1])

twisted = {
 "19nh_120058680": "-5 25 -70 140 -220 290 -330 331 -290 220 -140 70 -25 5",
 "18nh_22318862": "-5 20 -50 90 -130 160 -170 160 -130 91 -50 20 -5",
 "18nh_07591374": "-5 15 -30 45 -55 60 -55 45 -30 16 -5",
 "18nh_38665759": "-5 20 -45 76 -100 115 -115 100 -75 45 -20 5",
 "19nh_161628030": "-5 20 -50 90 -130 160 -170 160 -130 90 -50 21 -5",
 "19nh_170649459": "5 -25 75 -165 285 -409 505 -545 520 -435 315 -190 90 -30 5",
 "19nh_172408197": "-5 25 -75 165 -290 430 -550 620 -619 550 -430 290 -165 75 -25 5",
 "16nh_0244218 (eighth)": "-5 25 -70 145 -240 335 -405 431 -405 335 -240 145 -70 25 -5",
 "18nh_04806813 (ninth)": "5 -20 55 -119 215 -335 460 -565 625 -625 565 -460 335 -215 120 -55 20 -5",
}
def jones_and_homfly(sig):
    k = regina.Link.fromKnotSig(sig)
    j = k.jones(); lo, hi = j.minExp(), j.maxExp()
    c = [int(str(j[e])) for e in range(lo, hi + 1, 2)]
    m = regina.Link(k); m.reflect()
    return c, lo // 2, min(k.homfly().str(), m.homfly().str())

from_signatures = {}
for line in open("/work/twist/all-lengths/new_knots_registry.csv"):
    f = line.split(",")
    from_signatures["registry, volume " + f[1] + ", from " + f[2]] = f[3]
# The knots of the all-tangles program are read from its own registry file.
for line in open("/work/tangle-all/new_knots_all_tangles.csv"):
    if line.startswith("#"): continue
    f = line.strip().split(",")
    from_signatures["all-tangles, volume " + f[0] + ", from " + f[3]] = f[2]

groups = {}          # (Jones key, HOMFLY-PT or None) -> names
jones_of_sig_knots = {}
for name, sig in from_signatures.items():
    c, lo, h = jones_and_homfly(sig)
    v = list(c); v[-lo] -= 1                      # V - 1: the constant term sits at index -lo
    g5 = all(x % 5 == 0 for x in v)
    g6 = all(x % 6 == 0 for x in v)
    if not g5:
        print("not a knot for 5 (so not counted):", name, "| divisible by 6:", g6)
        continue
    jones_of_sig_knots.setdefault(key(c), []).append(name)
    groups.setdefault((key(c), h), []).append(name)
print("knots for 5 among registry and all-tangles, told apart by HOMFLY-PT up to mirror image:", len(groups))
for (k, h), names in groups.items():
    if len(names) > 1: print("   the same knot listed twice:", names)
clash = 0
for name, text in twisted.items():
    k = key([int(x) for x in text.split()])
    if k in jones_of_sig_knots:
        clash += 1
        print("twisted knot", name, "has the Jones polynomial of:", jones_of_sig_knots[k])
print("twisted knots:", len(twisted), "| different Jones polynomials among them:", len({key([int(x) for x in t.split()]) for t in twisted.values()}),
      "| of them sharing a Jones polynomial with a registry or all-tangles knot:", clash)
print("different knots for 5 outside the tables, if no twisted knot shares a polynomial:", len(groups) + len(twisted) - clash, "(plus", clash, "undecided)")
