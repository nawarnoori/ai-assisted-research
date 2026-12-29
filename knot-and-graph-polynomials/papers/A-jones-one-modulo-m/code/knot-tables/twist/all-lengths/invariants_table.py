# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Classical invariants of every knot for 5 in a sorted hit list.

    sage -python /work/twist/all-lengths/invariants_table.py < check-outputs/FILE.txt   (SageMath image)

FILE is an output of classify_all.sh, given on standard input. For each knot the script
prints: crossings of the drawing, determinant, signature and Alexander polynomial
(computed by SageMath from the planar diagram code), and the Alexander polynomial
computed by Regina as a second opinion. The sign of the signature depends on which
mirror image the drawing shows.
"""
import re, sys
sys.path.insert(0, "/work/pylib")
import regina
from sage.all import Link
text = sys.stdin.read()
for head, signature in re.findall(r"^((?:NOT A TABLE|table knot)[^\n]*)\n\s+signature (\S+)", text, re.M):
    knot = regina.Link.fromKnotSig(signature)
    sage_knot = Link([list(c) for c in knot.pdData()])
    alexander = sage_knot.alexander_polynomial()
    # A Laurent polynomial lists only its non-zero coefficients, so the gaps are filled in here.
    by_power = dict(zip(alexander.exponents(), alexander.coefficients()))
    coefficients = [int(by_power.get(e, 0)) for e in range(min(by_power), max(by_power) + 1)]
    if coefficients and coefficients[0] < 0: coefficients = [-c for c in coefficients]
    print(head[:64], flush=True)
    print("    crossings %d; determinant %d; signature %d" % (knot.size(), sage_knot.determinant(), sage_knot.signature()))
    print("    Alexander polynomial (SageMath):", coefficients)
    print("    Alexander polynomial (Regina)  :", knot.alexander(), flush=True)
