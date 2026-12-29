# Paper A uses this for the computation on all closed 3-braids of up to 14 letters (made by a referee). How to run it: see README.md of the paper folder.
# Compares the polynomials of E_three_braids.cpp (sample file given as argument) with
# SageMath's Jones polynomial of the closed braid.
import sys
from sage.all import BraidGroup, LaurentPolynomialRing, ZZ
B=BraidGroup(3); n=bad=mirror=0
for line in open(sys.argv[1]):
    w,p=line.split('|'); w=[int(x) for x in w.split()]
    V=B(w).jones_polynomial(variab='t'); V={int(e):int(c) for c,e in V.coefficients()} if hasattr(V.parent(),'is_exact') and not hasattr(V,'dict') else {int(e):int(c) for e,c in V.dict().items()}
    mine={int(a):int(b) for a,b in (x.split(':') for x in p.split())}
    n+=1
    if V==mine: pass
    elif {-e:c for e,c in mine.items()}==V: mirror+=1
    else:
        bad+=1; print(w,V,mine)
print(n,'words compared with SageMath, disagreements:',bad,'; equal only after t -> 1/t:',mirror)
