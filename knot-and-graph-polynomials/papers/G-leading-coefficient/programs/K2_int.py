# gcd of the coefficients of Top(Q^2/2) as a polynomial in the 21 entries of S=2l; independent: exact interpolation of the quadratic form with K2_alg
from K2_alg import *
from itertools import combinations
from math import gcd
pr=list(combinations(range(4),2));ix={p:i for i,p in enumerate(pr)}
def S(M,a,b,c,d):
    if a==b or c==d:return 0
    s=1
    if a>b:a,b,s=b,a,-s
    if c>d:c,d,s=d,c,-s
    return s*M[ix[a,b]][ix[c,d]]
def top(ent):
    M=[[0]*6 for _ in range(6)]
    for i,j in ent:M[i][j]=M[j][i]=1
    Q={}
    for a,b in pr:
        for c,d in pr:
            Q[(1<<a|1<<b,1<<c|1<<d)]=2*(2*S(M,a,b,c,d)-S(M,b,c,a,d)-S(M,c,a,b,d))
    return Xpow({k:v for k,v in Q.items() if v},2).get((15,15),0)
V=[(i,j) for i in range(6) for j in range(i,6)];d={v:top([v]) for v in V};g=0
for v in V:g=gcd(g,int(d[v]))
for u,v in combinations(V,2):g=gcd(g,int(top([u,v])-d[u]-d[v]))
print('gcd of coefficients',g)
