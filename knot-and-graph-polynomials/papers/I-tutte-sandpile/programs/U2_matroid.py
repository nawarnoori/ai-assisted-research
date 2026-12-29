"""R_10, the dual of K_5 and N[0,1](K_p), by methods independent of U2_check.rs."""
from itertools import combinations
from math import comb
from fractions import Fraction
def rank(rows):
    rows=[[Fraction(x) for x in r] for r in rows]; k=0
    for j in range(len(rows[0]) if rows else 0):
        i=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if i is None: continue
        rows[k],rows[i]=rows[i],rows[k]
        for i in range(k+1,len(rows)):
            f=rows[i][j]/rows[k][j]; rows[i]=[a-f*b for a,b in zip(rows[i],rows[k])]
        k+=1
    return k
def det(m):
    if not m: return 1
    return sum((-1)**j*m[0][j]*det([r[:j]+r[j+1:] for r in m[1:]]) for j in range(len(m)) if m[0][j])
from math import gcd
def report(name,M):
    """M: r x E unimodular matrix. Invariant factors by gcds of minors of M M^T."""
    r,E=len(M),len(M[0]); cols=list(zip(*M)); N={}
    for s in range(1<<E):
        A=[cols[i] for i in range(E) if s>>i&1]; k=rank(A) if A else 0
        N[r-k,len(A)-k]=N.get((r-k,len(A)-k),0)+1
    L=[[sum(a*b for a,b in zip(x,y)) for y in M] for x in M]; D=[1]
    for q in range(1,r+1):
        g=0
        for a in combinations(range(r),q):
            for b in combinations(range(r),q): g=gcd(g,det([[L[i][j] for j in b] for i in a]))
        D.append(g)
    uni=all(abs(det([[M[i][j] for j in c] for i in range(r)]))<=1 for c in combinations(range(E),r))
    print(name,"unimodular",uni,"factors",[D[q]//D[q-1] for q in range(1,r+1)],"Fitt_2",D[max(r-2,0)],"N00,N10,N01",N[0,0],N[1,0],N[0,1],"in Fitt_2:",N[1,0]%D[r-2]==0,N[0,1]%D[r-2]==0)
circ=[[-1,1,0,0,1],[1,-1,1,0,0],[0,1,-1,1,0],[0,0,1,-1,1],[1,0,0,1,-1]]
I=lambda n:[[int(i==j) for j in range(n)] for i in range(n)]
report("R_10",[a+b for a,b in zip(I(5),circ)])
e=list(combinations(range(5),2)); 
B=[[ (1 if v==a else 0)-(1 if v==b else 0) for a,b in e] for v in range(1,5)]
# spanning star at 0: B=[-I|C]; the dual is [C^T|I] up to signs
C=[row[4:] for row in B]; assert [r[:4] for r in B]==[[-x for x in r] for r in I(4)]
report("M(K_5)",B)
report("M*(K_5)",[[C[i][j] for i in range(4)]+I(6)[j] for j in range(6)])
# connected graphs with n vertices and n edges, by removing the component of vertex 1
def conn(P):
    tot=lambda n,m: comb(n*(n-1)//2,m); c={}
    for n in range(1,P+1):
        for m in range(n-1,n+1):
            # number of components beyond the first can be large, so subtract over all splits
            c[n,m]=tot(n,m)-sum(comb(n-1,k-1)*c.get((k,j),0)*tot(n-k,m-j) for k in range(1,n) for j in range(0,m+1))
        for m in range(n+1,P+1):
            c[n,m]=tot(n,m)-sum(comb(n-1,k-1)*c.get((k,j),0)*tot(n-k,m-j) for k in range(1,n) for j in range(0,m+1))
    return c
c=conn(23)
for p in (5,7,11,13,17,19,23): print("K_%d N[0,1]=%d mod p %d claimed %d"%(p,c[p,p],c[p,p]%p,(p-1)//2))
