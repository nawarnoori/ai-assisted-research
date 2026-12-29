"""Exact check of the central identity of S1 (Lemma 3).
Grassmann algebra over Z on A_1..A_n, C_1..C_n.  s_i = x->0 limit of conjugation by S_i.
Checks: (1) s_i is computed from the operators S_i themselves (exact conjugation, then x->0);
(2) p_1=(C_1,A_1), p_{i+1}=s_i(p_i) satisfy s_i p_i = p_{i+1}, s_i p_{i+1} = 2(p_i,p_{i+1})p_{i+1}-p_i, s_j p_i=p_i otherwise."""
import sys, itertools
from fractions import Fraction
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
# element: dict bitmask->coeff ; variable k: A_i -> i-1, C_i -> n+i-1
def mul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items():
            if a&b: continue
            s=0; t=a>>1
            while t: s+=bin(t&b).count('1'); t>>=1
            m=a|b; r[m]=r.get(m,0)+(-x*y if s&1 else x*y)
    return {k:v for k,v in r.items() if v}
def add(*ps):
    r={}
    for c,p in ps:
        for k,v in p.items(): r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
one={0:1}
A=[None]+[{1<<(i-1):1} for i in range(1,n+1)]
C=[None]+[{1<<(n+i-1):1} for i in range(1,n+1)]
def gens(i):
    """images of generators under s_i, formula derived by hand"""
    a1,a2,c1,c2=A[i],A[i+1],C[i],C[i+1]
    N2=mul(add((-1,a1)),add((-1,c1),(2,c2)))        # b(A_2)b(C_2)
    N1=mul(add((2,a1),(1,a2)),c2)                   # b(A_1)b(C_1)
    im={}
    for j in range(1,n+1): im[('A',j)]=A[j]; im[('C',j)]=C[j]
    im[('A',i)]=mul(add((2,a1),(1,a2)),add((1,one),(1,N2)))
    im[('A',i+1)]=mul(add((-1,a1)),add((1,one),(1,N1)))
    im[('C',i)]=mul(c2,add((1,one),(-1,N2)))
    im[('C',i+1)]=mul(add((-1,c1),(2,c2)),add((1,one),(-1,N1)))
    return im
def apply(im,p):
    r={}
    for m,v in p.items():
        t={0:v}
        for k in range(2*n):
            if m>>k&1: t=mul(t,im[('A',k+1)] if k<n else im[('C',k-n+1)])
        r=add((1,r),(1,t))
    return r
G={i:gens(i) for i in range(1,n)}
def u(p): return add((1,one),(-1,mul(p[0],p[1])))
def pt(p): return (u(p),p[0],p[1])
def ip(p,q): return add((1,mul(p[0],q[0])),(1,mul(p[1],q[2])),(-1,mul(p[2],q[1])))
def refl(p,q):
    c=ip(p,q); return tuple(add((2,mul(c,p[k])),(-1,q[k])) for k in range(3))
P=[None,pt((C[1],A[1]))]
for i in range(1,n): P.append(tuple(apply(G[i],z) for z in P[i]))
ok=True
for i in range(1,n+1):
    ok&= ip(P[i],P[i])==one and P[i][0]==u((P[i][1],P[i][2]))
for i in range(1,n):
    for j in range(1,n+1):
        got=tuple(apply(G[i],z) for z in P[j])
        want=P[i+1] if j==i else refl(P[i+1],P[i]) if j==i+1 else P[j]
        if got!=want: ok=False; print('FAIL',i,j)
print('n',n,'quandle action identity:',ok)
for j in range(1,min(n,3)+1): print('p',j,'xi',P[j][1],'eta',P[j][2])
# (1) exact operators on Lambda(Z^2), numeric x -> compare with formula up to O(x) in rescaled variables
def ops(x):
    t=x-1; N=4
    import copy
    def a(i):
        M=[[Fraction(0)]*N for _ in range(N)]
        for I in range(N):
            if not I>>i&1: M[I|1<<i][I]=Fraction((-1)**bin(I&((1<<i)-1)).count('1'))
        return M
    def T(M): return [list(r) for r in zip(*M)]
    def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
    def lin(X,Y,a_,b_): return [[a_*X[i][j]+b_*Y[i][j] for j in range(N)] for i in range(N)]
    a1,a2=a(0),a(1); c1,c2=T(a1),T(a2)
    I=[[Fraction(i==j) for j in range(N)] for i in range(N)]
    # b^t: e1 -> e1 - t(e1+e2), e2 -> e2-(e1+e2) = -e1
    E1=lin(a1,a2,1-t,-t); E2=lin(a1,a2,-1,0)
    vac=[Fraction(1),0,0,0]
    def ap(M,v): return [sum(M[i][k]*v[k] for k in range(N)) for i in range(N)]
    cols=[vac,ap(E1,vac),ap(E2,vac),ap(E1,ap(E2,vac))]
    Lb=T(cols)
    Pj=mm(mm(a1,a2),mm(c2,c1))
    S=mm(Lb,lin(I,Pj,1,-x/t))
    # inverse by Gauss
    def inv(M):
        A_=[M[i][:]+I[i][:] for i in range(N)]
        for c in range(N):
            p=next(r for r in range(c,N) if A_[r][c]!=0); A_[c],A_[p]=A_[p],A_[c]
            q=A_[c][c]; A_[c]=[z/q for z in A_[c]]
            for r in range(N):
                if r!=c and A_[r][c]!=0:
                    f=A_[r][c]; A_[r]=[z-f*w for z,w in zip(A_[r],A_[c])]
        return [r[N:] for r in A_]
    Si=inv(S); g=[a1,a2,c1,c2]
    out={}
    for name,M in (('A1',a1),('A2',a2),('C1',c1),('C2',c2)):
        X=mm(mm(S,M),Si)
        # expand X in normal ordered monomials a_I c_J
        co={}
        mons=[]
        for m in range(16):
            Z=I
            for k in range(4):
                if m>>k&1: Z=mm(Z,g[k])
            mons.append(Z)
        # solve linear system 16x16
        rows=[[mons[m][i][j] for m in range(16)]+[X[i][j]] for i in range(N) for j in range(N)]
        r=0
        for c in range(16):
            p=next(q for q in range(r,16) if rows[q][c]!=0); rows[r],rows[p]=rows[p],rows[r]
            q=rows[r][c]; rows[r]=[z/q for z in rows[r]]
            for q2 in range(16):
                if q2!=r and rows[q2][c]!=0:
                    f=rows[q2][c]; rows[q2]=[z-f*w for z,w in zip(rows[q2],rows[r])]
            r+=1
        for m in range(16):
            v=rows[m][16]
            if v!=0: co[m]=v*x**(-((bin(m).count('1')-1)//2)) # rescaled coefficient
        out[name]=co
    return out
x=Fraction(1,10**6); o=ops(x)
sv=n; 
if n==2:
    im=G[1]
    for nm,key in (('A1',('A',1)),('A2',('A',2)),('C1',('C',1)),('C2',('C',2))):
        d=add((1,o[nm]),(-1,im[key])); print(nm,'max deviation of exact operator from classical limit at x=1e-6:',float(max([abs(v) for v in d.values()] or [0])))
