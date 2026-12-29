# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Second, independent check of the 20-crossing knot for 5 found by the hosts' all-lengths
test (table knot 19nh_010757968 with crossing 2 replaced by a row of three crossings).

    sage -python /work/twist/all-lengths/confirm_knot_20.py     (SageMath image, from knot-tables)

Takes the knot from its 20-crossing signature, computes the Jones polynomial with Regina
and, from the planar diagram code, with SageMath's own program, and prints the code.
"""
import sys
sys.path.insert(0, "/work/pylib"); sys.path.insert(0, "/work")
import regina
from build_twisted import jones_by_regina, jones_by_sage

signature = "uabcdefghijfebklmnaolpqrshimoktqrdctpsgjnNSu1vvc--ZetSo"
link = regina.Link.fromKnotSig(signature)
print("crossings:", link.size(), "components:", link.countComponents())
by_regina = {e: c for e, c in jones_by_regina(link).items() if c}
code = [list(c) for c in link.pdData()]
print("PD", code)
by_sage = {e: c for e, c in jones_by_sage(code).items() if c}
print("Regina  :", sorted(by_regina.items()))
print("SageMath:", sorted(by_sage.items()))
mirror = {-e: c for e, c in by_sage.items()}
print("the two agree (allowing a mirror image):", by_regina == by_sage or by_regina == mirror)
minus_one = dict(by_regina); minus_one[0] = minus_one.get(0, 0) - 1
print("every coefficient of V - 1 divisible by 5:", all(c % 5 == 0 for c in minus_one.values()))
