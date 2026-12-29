"""D = kernel of the bracket  H(x)L_5 -> L_6 for H=<X1,X2>: pairs (A,B) of Lie elements of degree 5 with [X1,A]+[X2,B]=0.
Checks over Z: rank 3, the kernel is computed as a saturated lattice, and
S(A) = sum of the coefficients in A of the 16 words of length 5 that end in 2  ==  A[12222]+B[21111]  mod 2 on a Z-basis.
Also degree 3 (rank 1) and degree 4 (rank 0)."""
from itertools import product
def br(a,b):
    r={}
    for x,v in a.items():
        for y,w in b.items(): r[x+y]=r.get(x+y,0)+v*w; r[y+x]=r.get(y+x,0)-v*w
    return {k:v for k,v in r.items() if v}
def lyndon(n):
    return [w for w in map(''.join,product('12',repeat=n)) if all(w<w[i:] for i in range(1,n))]
def bas(w):                                   # standard bracketing of a Lyndon word: a Z-basis of the free Lie ring
    if len(w)==1: return {w:1}
    i=min(range(1,len(w)),key=lambda i:w[i:]); return br(bas(w[:i]),bas(w[i:]))
def add(u,v,c):
    r=dict(u)
    for k,x in v.items():
        r[k]=r.get(k,0)+c*x
        if not r[k]: del r[k]
    return r
def kernel(vecs):                             # integer kernel by unimodular row operations: rows (image, coordinates)
    n=len(vecs); rows=[(dict(v),[int(i==j) for j in range(n)]) for i,v in enumerate(vecs)]
    done=[]
    while True:
        live=[r for r in rows if r[0]]
        if not live: return [r[1] for r in rows]
        k=min(min(r[0]) for r in live)
        while True:
            c=[r for r in rows if k in r[0]]
            if len(c)==1: rows.remove(c[0]); break
            p=min(c,key=lambda r:abs(r[0][k]))
            for i,r in enumerate(rows):
                if r is not p and k in r[0]:
                    q=r[0][k]//p[0][k]; rows[i]=(add(r[0],p[0],-q),[a-q*b for a,b in zip(r[1],p[1])])
for n in (3,4,5):
    B=[bas(w) for w in lyndon(n)]; m=len(B); X=[{'1':1},{'2':1}]
    K=kernel([br(X[i],b) for i in (0,1) for b in B]); print('degree',n,'dim L_n',m,'rank of D',len(K))
    for c in K:
        P=[{},{}]
        for j,x in enumerate(c): P[j//m]=add(P[j//m],B[j%m],x)
        assert not add(br(X[0],P[0]),br(X[1],P[1]),1)
        S=sum(v for w,v in P[0].items() if w[-1]=='2')
        if n==3: print('  A',P[0],'B',P[1],'S',S)
        if n==5: e1,e2=P[1].get('21111',0),P[0].get('12222',0); print('  S',S,'B[21111]',e1,'A[12222]',e2,'congruent mod 2:',(S-e1-e2)%2==0)
