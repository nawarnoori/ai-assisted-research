"""Search: K_{3,3} and K_5 with small edge multiplicities (parallel classes a>0, paths a<0); smallest failures."""
import random,itertools
from U1_lib import *
from U1_first import check,K,KB
random.seed(5)
for name,(n0,E0) in [("K33",KB(3,3)),("K5",K(5))]:
    best=None;cnt=[0,0,0]
    for t in range(6000):
        M=[random.choice([1,1,1,2,3,-2,-3]) for _ in E0];n=n0;E=[]
        for (a,b),z in zip(E0,M):
            if z>0:E+=[(a,b)]*z
            else:
                c=a
                for _ in range(-z-1):E.append((c,n));c=n;n+=1
                E.append((c,b))
        if len(E)>(18 if name=="K33" else 16):continue
        h=snf(laplacian(n,E,[1]*len(E)))
        cnt[0]+=1
        if fitt(h,2)==1:continue
        cnt[1]+=1
        two,hyp,C=check(graph_N(n,E,[1]*len(E)),h)
        if two or hyp:
            cnt[2]+=1
            if best is None or len(E)<best[0]:best=(len(E),M,h,two,hyp,C)
    print(name,"tried, with Fitt_2 != 1, failures",cnt,"smallest",best,flush=True)
