# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Print the Jones polynomial of knots given by their signatures, with Regina.

    sage -python /work/twist/all-lengths/jones_of_signature.py SIGNATURE [...]   (SageMath image)
"""
import sys
sys.path.insert(0, "/work/pylib"); sys.path.insert(0, "/work")
import regina
from build_twisted import jones_by_regina
for signature in sys.argv[1:]:
    link = regina.Link.fromKnotSig(signature)
    print(signature[:20], link.size(), "crossings:", sorted((e, c) for e, c in jones_by_regina(link).items() if c))
