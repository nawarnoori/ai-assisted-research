"""Referee's own routines, written from the statements in the paper only.
Braid word: list of nonzero integers, i = sigma_i, -i = its inverse."""
from fractions import Fraction as Fr
from math import isqrt, factorial
from itertools import combinations
import random
P=(1<<61)-1
BASE=96
# ---------- Jones polynomial from Temperley-Lieb diagrams (Kauffman states)
def jones(n,w):
    """dict k->coefficient of s^k in V, s=t^(1/2)=A^-2. sigma_i -> A + A^-1 e_i, writhe = exponent sum"""
    l=len(w); K=l+n+2
    # diagram: tuple partner of points 0..n-1 (bottom), n..2n-1 (top)
    st={tuple([n+i for i in range(n)]+list(range(n))):1<<(BASE*K)}
    for g in w:
        i=abs(g)-1; new={}
        for d,v in st.items():
            a,b=(v<<BASE,v) if g>0 else (v,v<<BASE)
            new[d]=new.get(d,0)+a
            p,q=n+i,n+i+1
            if d[p]==q: b=-((b<<BASE)+(b>>BASE)); e=d
            else:
                e=list(d); x,y=d[p],d[q]; e[x]=y;e[y]=x;e[p]=q;e[q]=p; e=tuple(e)
            new[e]=new.get(e,0)+b
        st={d:v for d,v in new.items() if v}
    tot=0
    for d,v in st.items():
        seen=[0]*(2*n);c=0
        for a in range(2*n):
            if not seen[a]:
                c+=1;x=a
                while not seen[x]:
                    seen[x]=1;y=d[x];seen[y]=1;x=(y+n)%(2*n)
        for _ in range(c-1): v=-((v<<BASE)+(v>>BASE))
        tot+=v
    wr=sum(1 if g>0 else -1 for g in w)
    out={};k=0;sg=-1 if wr%2 else 1
    H=1<<(BASE-1);M=(1<<BASE)-1
    while tot:
        c=((tot+H)&M)-H
        if c: out[-(k-K)+(3*wr+l)//2]=sg*c
        tot=(tot-c)>>BASE;k+=1
    return out
def gbin(m,j):
    r=1
    for i in range(j): r=r*(m-i)
    return r//factorial(j)
def coeffs(n,w,J):
    """c_0..c_J of calV(beta) with V=(-s)^(e-n+1) calV"""
    V=jones(n,w); u=sum(1 if g>0 else -1 for g in w)-n+1
    c=[0]*(J+1)
    for k,v in V.items():
        assert (k-u)%2==0; m=(k-u)//2
        for j in range(J+1): c[j]+=v*(-1)**((m+j+u)%2)*gbin(m,j)
    return c
# ---------- linear algebra
def matmul(A,B): 
    Bt=list(zip(*B)); return [[sum(a*b for a,b in zip(r,c)) for c in Bt] for r in A]
def ident(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def smith(N):
    """unimodular U,V with U N V = diag(C',0); returns U,V,diag list, detU*detV"""
    n=len(N);A=[r[:] for r in N];U=ident(n);V=ident(n);sg=1
    def rs(i,j):
        nonlocal sg
        if i!=j: A[i],A[j]=A[j],A[i];U[i],U[j]=U[j],U[i];sg=-sg
    def cs(i,j):
        nonlocal sg
        if i!=j:
            for M in (A,V):
                for r in M: r[i],r[j]=r[j],r[i]
            sg=-sg
    k=0
    while k<n:
        piv=[(abs(A[i][j]),i,j) for i in range(k,n) for j in range(k,n) if A[i][j]]
        if not piv: break
        while True:
            _,i,j=min((abs(A[i][j]),i,j) for i in range(k,n) for j in range(k,n) if A[i][j])
            rs(k,i);cs(k,j);p=A[k][k];ok=True
            for i in range(k+1,n):
                q=A[i][k]//p
                if q:
                    A[i]=[a-q*b for a,b in zip(A[i],A[k])];U[i]=[a-q*b for a,b in zip(U[i],U[k])]
                if A[i][k]: ok=False
            for j in range(k+1,n):
                q=A[k][j]//p
                if q:
                    for M in (A,V):
                        for r in M: r[j]-=q*r[k]
                if A[k][j]: ok=False
            if ok: break
        k+=1
    return U,V,[A[i][i] for i in range(k)],sg
# ---------- Burau at t=-1
def b(g,y):
    y=list(y);i=abs(g)-1;p,q=y[i],y[i+1]
    if g>0:y[i],y[i+1]=2*p-q,p
    else:y[i],y[i+1]=q,2*q-p
    return y
def bword(w,y):
    for g in reversed(w): y=b(g,y)
    return y
def burau(n,w):
    cols=[bword(w,[int(i==j) for i in range(n)]) for j in range(n)]
    return [list(r) for r in zip(*cols)]
class Braid:
    def __init__(s,n,w):
        s.n=n;s.w=w;B=s.B=burau(n,w)
        s.N=[[int(i==j)-B[i][j] for j in range(1,n)] for i in range(1,n)]
        U,V,d,sg=smith(s.N);s.U,s.V,s.d,s.sg=U,V,d,sg
        s.nu=n-1-len(d);D=sg
        for x in d:D*=x
        s.D=D;s.tors=abs(D);r=len(d)
        s.kap=[[0]+U[i] for i in range(r,n-1)]             # forms on M vanishing on e1
        s.y=[[0]+[V[i][j] for i in range(n-1)] for j in range(r,n-1)]
        # letters
        s.let=[];g=ident(n);gi=ident(n)  # g=b(prefix), gi inverse
        for x in w:
            i=abs(x)-1
            f1=[r[i] for r in g];f2=[r[i+1] for r in g]
            s.let.append((1 if x>0 else -1,f1,f2,gi[i][:],gi[i+1][:]))
            m=burau(n,[x]);mi=burau(n,[-x]);g=matmul(g,m);gi=matmul(mi,gi)
    def Q(s,k1,k2,y1,y2):
        """value on two forms (given as row vectors) and two vectors"""
        dot=lambda a,c:sum(x*z for x,z in zip(a,c));t=0
        for e,f1,f2,p1,p2 in s.let:
            t+=e*(dot(k1,f1)*dot(k2,f2)-dot(k1,f2)*dot(k2,f1))*(dot(p1,y1)*dot(p2,y2)-dot(p2,y1)*dot(p1,y2))
        return t
    def K(s):
        """basis of the lattice K (odd n) from the y basis"""
        assert s.n%2
        alt=lambda y:sum((-1)**i*c for i,c in enumerate(y))
        return [[c-alt(y) for c in y] for y in s.y]
def form(v):
    """row vector of <v,.> for v in W: v=sum a_k w_k, <w_k,y>=y_{k+1}-y_k"""
    n=len(v);a=0;r=[0]*n
    for k in range(n-1):
        a=v[k]-a; r[k+1]+=a;r[k]-=a
    return r
# ---------- exterior algebra on pairs (u-mask, v-mask), mod P or exact
def wsign(a,b_):
    s=0;a>>=1
    while a: s+=bin(a&b_).count('1');a>>=1
    return -1 if s&1 else 1
def emul(X,Y):
    """product in Lambda(u)\\otimes Lambda(v) with the convention that pairs commute:
    functions multiply as det*det, so signs of the two factors multiply independently"""
    Z={}
    for (a,c),x in X.items():
        for (e,f),y in Y.items():
            if a&e or c&f: continue
            k=(a|e,c|f);Z[k]=Z.get(k,0)+x*y*wsign(a,e)*wsign(c,f)
    return {k:v for k,v in Z.items() if v}
def topcoef(X,nu):
    f=(1<<nu)-1;return X.get((f,f),0)
def curv_elem(q,nu):
    X={}
    for i,j in combinations(range(nu),2):
        for k,l in combinations(range(nu),2):
            v=q(i,j,k,l)
            if v:X[(1<<i|1<<j,1<<k|1<<l)]=v
    return X
def expo_top(X,nu):
    """top coefficient of X^j/j!, nu=2j"""
    j=nu//2;Z={(0,0):1}
    for _ in range(j):Z=emul(Z,X)
    t=topcoef(Z,nu);f=factorial(j)
    return Fr(t,f)
# ---------- signature of the symmetrised Seifert matrix of the closed braid
def seifert_sym(n,w):
    w=list(w)
    for i in range(1,n):
        if i not in w and -i not in w: w+=[i,-i]
    col={}
    for p,g in enumerate(w): col.setdefault(abs(g),[]).append(p)
    loops=[(c,ps[a],ps[a+1]) for c,ps in sorted(col.items()) for a in range(len(ps)-1)]
    e=[1 if g>0 else -1 for g in w];m=len(loops);S=[[0]*m for _ in loops]
    for i,(c,p,q) in enumerate(loops):
        S[i][i]=-(e[p]+e[q])
        for j,(c2,r,t) in enumerate(loops):
            if c2==c and r==q: S[i][j]=S[j][i]=e[q]
            if c2==c+1:
                if p<r<q<t: S[i][j]=S[j][i]=-1
                if r<p<t<q: S[i][j]=S[j][i]=1
    return S
def signature(S):
    A=[[Fr(x) for x in r] for r in S];n=len(A);sg=0;rk=0;act=list(range(n))
    while act:
        p=next((i for i in act if A[i][i]),None)
        if p is None:
            pr=next(((i,j) for i in act for j in act if A[i][j]),None)
            if pr is None:break
            i,j=pr
            for k in range(n):A[i][k]+=A[j][k]
            for k in range(n):A[k][i]+=A[k][j]
            p=i
        d=A[p][p];sg+=1 if d>0 else -1;rk+=1;act.remove(p)
        for i in act:
            f=A[i][p]/d
            if f:
                for k in act:A[i][k]-=f*A[p][k]
    return sg,rk
def rnd(n,l,rng):
    return [rng.choice([-1,1])*rng.randrange(1,n) for _ in range(l)]
def inv(w):return [-g for g in reversed(w)]
