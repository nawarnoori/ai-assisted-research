"""R9, item 7: |c_j| of the ring links with short braids (words of Paper F, X1_ring_j.word), with the referee's own routines"""
from R3_AB import *
from math import gcd
P0="../../F-jones-and-colourings/programs/X1_ring_%d.word"
def v(p,x):
    k=0
    while x%p==0:x//=p;k+=1
    return k
for j in (3,4,5):
    s=open(P0%j).read().split();w=[int(x) for x in s]
    n,l=w[:2];w=w[2:];assert n==2*j+1 and l==len(w)
    B=Braid(n,w);kap,y,DK=Klattice_bases(B);c=int(top_even(B,kap,y))*DK
    a=4**j;d=1
    for i in range(1,j+1):d*=2*i+1
    print("j",j,"strands",n,"letters",len(w),"nu",B.nu,"|Tors|",B.tors,"c_j",c,"v3",v(3,c),"gcd with T(2j+1,4j+2) and T(3,6)^#j:",gcd(c,gcd(a*d,12**j)),"= 3*4^j:",3*4**j,flush=True)
    if j==3:print("   from Kauffman states:",coeffs(n,w,3))
