"""Noble and Royle's exponent d-1 for f_1 = N[1,0]+N[0,1] at other odd primes: wheels with n spokes.
K(W_n) is computed as invariant factors; planar graphs, d = 2 at the primes shown."""
import sys
sys.dont_write_bytecode=True
from U2_section4 import smith,lap
for n,p in ((4,3),(5,11),(8,7),(10,5)):
    E=[(i,(i+1)%n) for i in range(n)]+[(i,n) for i in range(n)]; f=[0,0]; V=n+1
    for s in range(1<<len(E)):
        q=s.bit_count()
        if q<n-1 or q>n+1: continue
        l=list(range(V)); k=V
        for i,(a,b) in enumerate(E):
            if s>>i&1:
                while l[a]!=a: a=l[a]
                while l[b]!=b: b=l[b]
                if a!=b: l[a]=b; k-=1
        c,m=k-1,q-V+k
        if c+m==0: f[0]+=1
        if c+m==1: f[1]+=1
    h=[x for x in smith(lap(V,E,[1]*len(E))) if x!=1]
    print("wheel",n,"K",h,"trees",f[0],"f_1",f[1],"p",p,"d",sum(x%p==0 for x in h),"f_1 mod p",f[1]%p)
