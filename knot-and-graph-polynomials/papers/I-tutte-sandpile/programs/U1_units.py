"""Planar graphs with random integer weights prime to p: p-part of N[c,m](w) against the p-part of Fitt_{2(c+m)}(coker L_w)."""
import random
from collections import defaultdict
from U1_lib import *
from U1_planar import make
random.seed(9);S=defaultdict(int)
def val(x,p):
    if x==0:return 10**6
    k=0
    while x%p==0:x//=p;k+=1
    return k
while S["graphs"]<6000:
    p=random.choice([2,3,5,7]);n,E=make();w=[]
    for _ in E:
        z=random.randint(-9,9)
        while z%p==0:z=random.randint(-9,9)
        w.append(z)
    h=snf(laplacian(n,E,w));S["graphs"]+=1
    if val(fitt(h,2),p)==0: continue
    S["p divides Fitt_2"]+=1;S["p divides Fitt_4"]+=val(fitt(h,4),p)>0
    S["failures"]+=any(val(v,p)<val(fitt(h,2*(c+m)),p) for (c,m),v in graph_N(n,E,w).items())
print(dict(S))
