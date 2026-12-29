"""Smallest found planar graph with d_3=2 and 3 not dividing N[0,1]; R10 values; the K33 variant used in the planarity theorem."""
import random
from U1_lib import *
from U1_planar import make
random.seed(2);best=None
for _ in range(4000):
    n,E=make()
    if len(E)>12: continue
    h=snf(laplacian(n,E,[1]*len(E)))
    if sum(x%3==0 for x in h)!=2: continue
    N=graph_N(n,E,[1]*len(E))
    if N[(0,1)]%3 and (best is None or len(E)<len(best[1])): best=(n,E,h,N[(0,0)],N[(1,0)],N[(0,1)])
print("d_3=2, 3 does not divide N[0,1]:",best)
sg=[[-1,1,0,0,1],[1,-1,1,0,0],[0,1,-1,1,0],[0,0,1,-1,1],[1,0,0,1,-1]]
R=[[int(i==j) for j in range(5)]+sg[i] for i in range(5)];N=matroid_N(R,[1]*10)
print("R10 h",snf(gram(R,[1]*10)),"N00,N10,N01",N[(0,0)],N[(1,0)],N[(0,1)])
M=[1,-2,1,2,1,2,2,1,-3];E0=[(i,3+j) for i in range(3) for j in range(3)];n=6;E=[]
for (a,b),z in zip(E0,M):
    if z>0:E+=[(a,b)]*z
    else:
        c=a
        for _ in range(-z-1):E.append((c,n));c=n;n+=1
        E.append((c,b))
N=graph_N(n,E,[1]*len(E));print("K33 variant",n,E,snf(laplacian(n,E,[1]*len(E))),"N10,N01",N[(1,0)],N[(0,1)])
