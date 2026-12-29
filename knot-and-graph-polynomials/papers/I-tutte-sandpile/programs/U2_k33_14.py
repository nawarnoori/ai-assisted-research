"""The 14-edge violation from K_{3,3} found by U2_check search: all 2^14 subsets, and gcds of minors."""
from itertools import combinations
from math import gcd
from U2_section4 import smith,lap,cc
k=[1,1,-2,2,2,1,2,2,1]; n=6; E=[]
for (a,b),m in zip([(i,j) for i in range(3) for j in range(3,6)],k):
    if m>0: E+=[(a,b)]*m
    else: E+=[(a,n),(n,b)]; n+=1
c={}
for s in range(1<<len(E)):
    A=[E[i] for i in range(len(E)) if s>>i&1]; q=cc(n,A)
    if q==1: c[len(A)-n+1]=c.get(len(A)-n+1,0)+1
print("vertices",n,"edges",len(E),"K",smith(lap(n,E,[1]*len(E))),"trees",c[0],"N[0,1]",c[1])
