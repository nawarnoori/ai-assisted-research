# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Try to redraw the three knots for 5 known only with 21 crossings using 20 crossings.

    sage -python /work/twist/all-lengths/reduce_21.py HEIGHT [NAME=SIGNATURE ...]    (SageMath image)

Without NAME=SIGNATURE arguments it takes the three knots listed below.

Uses Regina's exhaustive simplification, which tries every sequence of Reidemeister moves
that never goes more than HEIGHT crossings above the starting number. A drawing with 20
crossings would show that the crossing number is exactly 20 (it cannot be below 20,
because the tables up to 19 crossings hold only four knots for 5 and these differ from
all four).
"""
import sys
sys.path.insert(0, "/work/pylib")
import regina
height = int(sys.argv[1])
KNOTS = {
    "twin of 19nh_089725130 (from 19nh_014558225)": "vabcdefghijklmnogpqhodcnmlirsfebturqpsatkjuNTwLOCm-Gd89pN",
    "new polynomial (from 19nh_017170941)": "vabcdefghbijklcmgnopqrskldmhnoatusrqefpujitxPKRnjnlDioHF8",
    "third knot with the polynomial of 19nh_093843735 (from 19nh_057418615)": "vabcdefghijklmgnopqrnfedasmhrocbtukjpqilutsRvLj1Ymhb2IHN5",
}
if len(sys.argv) > 2:
    KNOTS = dict(argument.split("=", 1) for argument in sys.argv[2:])
for name, signature in KNOTS.items():
    link = regina.Link.fromKnotSig(signature)
    found = link.simplifyExhaustive(height, 2)
    print(name, ": smaller drawing found:", found, "; crossings now:", link.size(), "; signature", link.knotSig(), flush=True)
