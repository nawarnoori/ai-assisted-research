# Paper A uses this for the counts of Jones polynomials modulo 2 and 3 (the section on counting). How to run it: see README.md of the paper folder.
"""Recompute with Regina the Jones polynomials modulo 2 of the representative knots.

    sage -python -u /work/census/check_representatives_with_regina.py FILE

FILE is written by census/representatives_modulo_2.py. For each line the script builds the
knot from its signature, lets Regina compute the Jones polynomial, reduces it modulo 2 and
compares lowest power and coefficients with the line. It prints the number of agreements
and every disagreement.
"""
import csv
import sys

sys.path.insert(0, "/work")
sys.path.insert(0, "/work/pylib")
import regina
from chain_glue import jones_of

agree = wrong = 0
for name, signature, low, bits in csv.reader(open(sys.argv[1])):
    link = regina.Link.fromKnotSig(signature)
    jones = jones_of([tuple(c) for c in link.pdData()])
    odd = sorted(e for e, c in jones.items() if c % 2)
    mine = (odd[0], "".join("1" if e in odd else "0" for e in range(odd[0], odd[-1] + 1)))
    if mine == (int(low), bits):
        agree += 1
    else:
        wrong += 1
        print("DISAGREE", name, low, bits, mine, flush=True)
    if (agree + wrong) % 5000 == 0:
        print(agree + wrong, "checked", flush=True)
print(f"{agree} agree, {wrong} disagree")
