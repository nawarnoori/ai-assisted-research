# Exact/mod-P evaluation of the leading coefficient of V_L at t=-1 and of the crossing formulas of K1.
# Convention: V_L = (-s)^(e-n+1) * calV, calV = sum over A in {2..n} t^|A| <A|S_beta|A> = sum c_j x^j.
import numpy as np, itertools
from fractions import Fraction as Fr
P=2147483629                      # prime; all comparisons are modulo P (int64 products stay below 2^62)
def calV(word,n,X):               # c_0..c_{X-1} modulo P
    N=1<<n; M=np.zeros((N,N//2,X),dtype=np.int64); cols=np.arange(0,N,2); M[cols,np.arange(N//2),0]=1
    idx=np.arange(N)
    def mt(Z):
        W=-Z; W[...,1:]+=Z[...,:-1]; return W%P
    for g in reversed(word):
        i=abs(g)-1; a=idx[((idx>>i)&1==1)&((idx>>(i+1))&1==0)]; c=a^(1<<i)^(1<<(i+1)); A,C=M[a],M[c]
        if g>0: w=(mt(A)+C)%P
        else: w=(A-np.cumsum(C,axis=-1))%P
        M[a]=(A-w)%P; M[c]=(C-w)%P
    out=np.zeros(X,dtype=object); tp=[np.array([1]+[0]*(X-1),dtype=object)]
    for k in range(n):
        z=tp[-1]; w=-z; w[1:]+=z[:-1]; tp.append(w)
    for k in range(n):
        sel=[q for q in range(N//2) if bin(q).count('1')==k]
        v=np.array([int(z) for z in M[cols[sel],sel].sum(axis=0)%P],dtype=object) if len(sel) else None
        for u in range(X): out[u:]+=tp[k][u]*v[:X-u]
    return [int(z)%P for z in out]
def b0(g,n):
    B=np.eye(n,dtype=object); i=abs(g)-1
    if g>0: B[i,i]=2;B[i,i+1]=-1;B[i+1,i]=1;B[i+1,i+1]=0
    else:   B[i,i]=0;B[i,i+1]=1;B[i+1,i]=-1;B[i+1,i+1]=2
    return B
def smith(A):                     # U A V = diag, U,V in GL(Z); returns diagonal, U, V, det U*det V
    A=[[int(z) for z in r] for r in A]; r=len(A); U=[[int(i==j) for j in range(r)] for i in range(r)]; V=[q[:] for q in U]; s=0; sg=1
    while s<r:
        nz=[(abs(A[i][j]),i,j) for i in range(s,r) for j in range(s,r) if A[i][j]]
        if not nz: break
        _,i,j=min(nz)
        if i!=s: A[s],A[i]=A[i],A[s]; U[s],U[i]=U[i],U[s]; sg=-sg
        if j!=s:
            sg=-sg
            for M in (A,V):
                for R in M: R[s],R[j]=R[j],R[s]
        ok=True
        for i in range(s+1,r):
            f=A[i][s]//A[s][s]
            if f: A[i]=[x-f*y for x,y in zip(A[i],A[s])]; U[i]=[x-f*y for x,y in zip(U[i],U[s])]
            ok&=A[i][s]==0
        for j in range(s+1,r):
            f=A[s][j]//A[s][s]
            if f:
                for M in (A,V):
                    for R in M: R[j]-=f*R[s]
            ok&=A[s][j]==0
        if ok: s+=1
    return [A[i][i] for i in range(r)],np.array(U,dtype=object),np.array(V,dtype=object),sg
class Link:
    def __init__(L,word,n):
        L.word,L.n=word,n; B=np.eye(n,dtype=object); L.pre=[]
        for g in word: L.pre.append(B); B=B.dot(b0(g,n))
        L.B=B; N=(np.eye(n,dtype=object)-B)[1:,1:]
        d,U,V,sg=smith(N); L.d=[abs(z) for z in d if z]; L.nu=r=sum(z==0 for z in d); m=n-1
        L.T=1
        for z in d:
            if z: L.T*=z
        L.D=L.T*sg; L.T=abs(L.T)                    # D = det C' / (det U det V)
        L.kap=[np.array([0]+list(U[m-r+j]),dtype=object) for j in range(r)]
        L.y=[np.array([0]+list(V[:,m-r+j]),dtype=object) for j in range(r)]
        G=np.zeros((n,n),dtype=object); Dg=np.zeros((m,m),dtype=object)
        for i in range(m-r): Dg[i,i]=pow(int(d[i]),-1,P)
        G[1:,1:]=V.dot(Dg).dot(U)%P
        L.g=B.dot(G)%P                               # g(f,psi) = psi (B i G p) f
        L.Kp=np.array(L.kap,dtype=object).reshape(r,n); L.Ym=np.array(L.y,dtype=object).reshape(r,n).T
        # transported crossings: pairs (f1,psi1),(f2,psi2), sign
        L.cr=[]
        for g,b in zip(word,L.pre):
            i=abs(g)-1; bi=np.eye(n,dtype=object)
            L.cr.append((1 if g>0 else -1,i,b))
        L.inv=[]; Bi=np.eye(n,dtype=object)
        for g in word: L.inv.append(Bi); Bi=b0(-g,n).dot(Bi)
    def Qs(L):                                       # list of (sign,f1,f2,psi1,psi2)
        return [(s,b[:,i],b[:,i+1],bi[i],bi[i+1]) for (s,i,b),bi in zip(L.cr,L.inv)]
    # elements of Lambda(K*)xLambda(K*): dict (I,J)->coefficient mod P
    def pairs(L,c,prs,acc):                          # add c * f_1..f_l x psi_1..psi_l evaluated on (kappa;y)
        r=L.nu; l=len(prs)
        if l>r: return
        a=[L.Kp.dot(f) for f,_ in prs]; b=[q.dot(L.Ym) for _,q in prs]
        subs=list(itertools.combinations(range(r),l))
        da=[det([[a[u][v] for v in I] for u in range(l)]) for I in subs]; db=[det([[b[u][v] for v in I] for u in range(l)]) for I in subs]
        for I,x in zip(subs,da):
            if x:
                for J,z in zip(subs,db):
                    if z: acc[I,J]=(acc.get((I,J),0)+c*x*z)
    def Q(L):
        acc={}
        for s,f1,f2,q1,q2 in L.Qs(): L.pairs(s,[(f1,q1),(f2,q2)],acc)
        return {k:v for k,v in acc.items() if v}
    def even(L):                                     # D * Top(Q^j/j!)
        j=L.nu//2; return L.D*divpow(L.Q(),j,L.nu).get((tuple(range(L.nu)),)*2,0)
    def oneT(L):
        """A_eff (one pair) and T_eff (three pairs) as elements mod P"""
        n=L.n; A={}; T={}; g=L.g; Q=L.Qs()
        for m in range(n):
            e=np.zeros(n,dtype=object); e[m]=1; L.pairs(-1,[(e,e)],A)
        for (s,i,b),bi in zip(L.cr,L.inv):
            w=b[:,i]+b[:,i+1]
            L.pairs(-1 if s>0 else 1,[(w,bi[i+1] if s>0 else bi[i])],A)
        for s,f1,f2,q1,q2 in Q:
            G=lambda f,q:int(q.dot(g).dot(f))%P
            L.pairs(s*G(f2,q1),[(f1,q2)],A); L.pairs(s*G(f1,q2),[(f2,q1)],A)
            L.pairs(-s*G(f1,q1),[(f2,q2)],A); L.pairs(-s*G(f2,q2),[(f1,q1)],A)
        if L.nu>=3:
            for u,(s,f1,f2,q1,q2) in enumerate(Q):
                for v,(z,f3,f4,q3,q4) in enumerate(Q):
                    for (fa,qa,fo,qo) in ((f1,q1,f2,q2),(f2,q2,f1,q1)):
                        for (fb,qb,fp,qp) in ((f3,q3,f4,q4),(f4,q4,f3,q3)):
                            # Green's function of the closed braid: psi_u(f_v)[u<v] + g(f_v,psi_u)
                            c=(int(qa.dot(g).dot(fb))+(int(qa.dot(fb)) if u<v else 0))%P
                            if c: L.pairs(s*z*c%P,[(fa,qb),(fo,qo),(fp,qp)],T)
        return {k:v%P for k,v in A.items() if v%P},{k:v%P for k,v in T.items() if v%P}
    def odd(L):
        r=L.nu; j=(r+1)//2; A,T=L.oneT(); Q=L.Q(); full=(tuple(range(r)),)*2
        x=mul(divpow(Q,j-1,r),A,r).get(full,0); y=mul(divpow(Q,j-2,r),T,r).get(full,0) if j>=2 else 0
        return -L.D*(x+y),x%P,y%P                    # (-1)^r = -1
def det(M):
    l=len(M)
    if l==1: return M[0][0]
    if l==2: return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return sum((-1)**k*M[0][k]*det([R[:k]+R[k+1:] for R in M[1:]]) for k in range(l))
def sgn(I,J): return (-1)**sum(a>b for a in I for b in J)
def mul(X,Y,r):
    o={}
    for (I,J),a in X.items():
        for (K,L),b in Y.items():
            if set(I)&set(K) or set(J)&set(L): continue
            k=(tuple(sorted(I+K)),tuple(sorted(J+L))); o[k]=o.get(k,0)+sgn(I,K)*sgn(J,L)*a*b
    return {k:v for k,v in o.items() if v}
def divpow(X,j,r):
    o={((),()):1}
    for k in range(1,j+1):
        o=mul(o,X,r); o={q:(v//k if v%k==0 else None) for q,v in o.items()}; assert None not in o.values()
    return o
