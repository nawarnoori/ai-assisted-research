# Tests every identity of the hand proof of Theorem P on explicit closed braids (not used in the proof).
# V = sum over A in {2..n} of t^|A| <A|S_beta|A>  (Lemma 10.1 of Paper E), modulo 3^8 and x^6.
import numpy as np, random, sys, itertools
MOD=3**8; X=6
def tl_apply(M,n,i,inv):
    # M[state, column, power of x]; S_i = 1-h_i, S_i^-1 = 1-t^-1 h_i ; h: e_i->t w, e_{i+1}->w, 0 on 1 and e_i e_{i+1}
    b0,b1=1<<i,1<<(i+1); idx=np.arange(1<<n)
    a=idx[((idx&b0)!=0)&((idx&b1)==0)]; c=a^b0^b1
    A,C=M[a],M[c]
    def mulx(Z):
        W=np.zeros_like(Z); W[...,1:]=Z[...,:-1]; return W
    def mult(Z): return (mulx(Z)-Z)%MOD            # times t=-1+x
    if not inv: w=(mult(A)+C)%MOD                  # h(aA+cC)=(tA+C)w
    else:                                          # t^-1 h : A + t^-1 C, t^-1=-(1+x+x^2+..)
        w=(A-np.cumsum(C,axis=-1))%MOD
    M[a]=(A-w)%MOD; M[c]=(C-w)%MOD
def calV(word,n):
    M=np.zeros((1<<n,1<<n,X),dtype=np.int64); M[np.arange(1<<n),np.arange(1<<n),0]=1
    for g in reversed(word): tl_apply(M,n,abs(g)-1,g<0)
    out=np.zeros(X,dtype=np.int64)
    tp=[np.array([1]+[0]*(X-1),dtype=object)]
    for k in range(n):
        z=tp[-1]; w=-z.copy(); w[1:]+=z[:-1]; tp.append(w)
    for A in range(0,1<<n,2):       # index 1 (bit 0) not in A
        p=tp[bin(A).count('1')]; q=M[A,A]
        for u in range(X):
            if p[u]: out[u:]=(out[u:]+int(p[u])*q[:X-u])%MOD
    return [int(v) for v in out]
def b0(g,n):
    B=np.eye(n,dtype=object); i=abs(g)-1
    if g>0: B[i,i]=2;B[i,i+1]=-1;B[i+1,i]=1;B[i+1,i+1]=0
    else:   B[i,i]=0;B[i,i+1]=1;B[i+1,i]=-1;B[i+1,i+1]=2
    return B
def burau(word,n,m=MOD):
    B=np.eye(n,dtype=object)
    for g in word: B=B.dot(b0(g,n))%m
    return B
def form(n):   # <e-coordinates of v in W | y> : matrix Om with <v,y>=v^T Om y for v in W, through v=sum a_k w_k
    # a_k = v_k - v_{k-1} + ... ; <w_k,y>=y_{k+1}-y_k
    Om=np.zeros((n,n),dtype=object)
    for k in range(1,n):
        for j in range(1,k+1):
            s=(-1)**(k-j); Om[j-1,k]+=s; Om[j-1,k-1]-=s
    return Om
def local_smith(N,m):
    # U N V = diag(C,0) mod m, unit pivots only; returns (r, D-part, U, V, clean)
    N=N.copy()%m; r=N.shape[0]; U=np.eye(r,dtype=object); V=np.eye(r,dtype=object); det=1; k=0; sg=1
    while k<r:
        piv=next(((i,j) for i in range(k,r) for j in range(k,r) if N[i,j]%3),None)
        if piv is None: break
        i,j=piv
        if i!=k: N[[i,k]]=N[[k,i]];U[[i,k]]=U[[k,i]];sg=-sg
        if j!=k: N[:,[j,k]]=N[:,[k,j]];V[:,[j,k]]=V[:,[k,j]];sg=-sg
        inv=pow(int(N[k,k]),-1,m); det=det*N[k,k]%m
        for a in range(k+1,r):
            f=N[a,k]*inv%m; N[a]=(N[a]-f*N[k])%m; U[a]=(U[a]-f*U[k])%m
        for a in range(k+1,r):
            f=N[k,a]*inv%m; N[:,a]=(N[:,a]-f*N[:,k])%m; V[:,a]=(V[:,a]-f*V[:,k])%m
        k+=1
    clean=not np.any(N[k:,k:]%m)
    return r-k, det*sg%m, U, V, clean
def data(word,n,m):
    """corank c mod 3, whether N=diag(C,0) mod m, D, kernel k_j in W, and Q on K in the W-version and in the trace version"""
    B=burau(word,n,m); N=(np.eye(n,dtype=object)-B)[1:,1:]%m
    c,D,U,V,clean=local_smith(N,m)
    ys=[np.array([0]+list(V[:,n-1-c+j]),dtype=object)%m for j in range(c)]
    kap=[np.array([0]+list(U[n-1-c+j]),dtype=object)%m for j in range(c)]
    alt=np.array([(-1)**i for i in range(n)],dtype=object)
    ks=[(y-int(alt.dot(y)))%m for y in ys]     # y - a(y) f_0 in W
    return B,c,clean,D,ys,kap,ks
def Qtensor(word,n,m,cov,vec):
    c=len(cov); prs=list(itertools.combinations(range(c),2)); q=np.zeros((len(prs),len(prs)),dtype=object)
    cov=[v.copy() for v in cov]; vec=[v.copy() for v in vec]
    for g in word:
        i=abs(g)-1; s=1 if g>0 else -1
        L=[cov[a][i]*cov[b][i+1]-cov[a][i+1]*cov[b][i] for a,b in prs]
        Rr=[vec[a][i]*vec[b][i+1]-vec[a][i+1]*vec[b][i] for a,b in prs]
        q=(q+s*np.outer(np.array(L,dtype=object),np.array(Rr,dtype=object)))%m
        G=b0(g,n); Gi=b0(-g,n)
        cov=[v.dot(G)%m for v in cov]; vec=[Gi.dot(v)%m for v in vec]
    return prs,q
def idet(M):   # integer determinant by permutations (small sizes)
    r=len(M); t=0
    for p in itertools.permutations(range(r)):
        s=1
        for a in range(r):
            for b in range(a): s*=-1 if p[b]>p[a] else 1
        for a in range(r): s*=int(M[a][p[a]])
        t+=s
    return t
