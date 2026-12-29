"""Own programs of the second referee, written from the definitions in Paper G only."""
import subprocess, os, itertools, random, math
from fractions import Fraction as Fr
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__))
def jones(links):
    inp="\n".join(" ".join(map(str,(n,)+tuple(w))) for n,w in links)+"\n"
    r=subprocess.run([HERE+"/R11_jones"],input=inp,capture_output=True,text=True)
    if r.returncode: raise RuntimeError(r.stderr[-300:])
    return [(int(l.split()[0]),list(map(int,l.split()[1:]))) for l in r.stdout.splitlines()]
def limit(V,j):
    """(re,im) of V/(s^2+1)^j at s=i, or None if the division is not exact"""
    e,c=V; c=c[:]
    for _ in range(j):
        q=[0]*max(len(c)-2,0)
        for k in range(len(c)-1,1,-1):
            q[k-2]=c[k]; c[k-2]-=c[k]
        if any(c[:2]): return None
        c=q
    re=im=0
    for k,x in enumerate(c):
        p=(e+k)%4
        if p==0: re+=x
        elif p==1: im+=x
        elif p==2: re-=x
        else: im-=x
    return re,im
def order(V):
    j=0
    while limit(V,j)==(0,0): j+=1
    return j
def ipow(k,x):  # i^k * x for a real x
    k%=4; return [(x,0),(0,x),(-x,0),(0,-x)][k]
# ---------- integer linear algebra
def mm(A,B):
    Bt=list(zip(*B)); return [[sum(a*b for a,b in zip(r,c) if a and b) for c in Bt] for r in A]
def I(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def smithlike(N):
    """U N V = diag(C',0): C' diagonal, U,V unimodular"""
    m=len(N);A=[r[:] for r in N];U=I(m);V=I(m);k=0
    while True:
        best=None
        for i in range(k,m):
            for j in range(k,m):
                if A[i][j] and (best is None or abs(A[i][j])<best[0]): best=(abs(A[i][j]),i,j)
        if best is None: break
        _,i,j=best
        A[k],A[i]=A[i],A[k];U[k],U[i]=U[i],U[k]
        for M in (A,V):
            for r in M: r[k],r[j]=r[j],r[k]
        done=True
        for i in range(k+1,m):
            q=A[i][k]//A[k][k]
            if q:
                A[i]=[x-q*y for x,y in zip(A[i],A[k])];U[i]=[x-q*y for x,y in zip(U[i],U[k])]
            if A[i][k]: done=False
        for j in range(k+1,m):
            q=A[k][j]//A[k][k]
            if q:
                for M in (A,V):
                    for r in M: r[j]-=q*r[k]
            if A[k][j]: done=False
        if done:k+=1
    return U,V,[A[i][i] for i in range(k)]
def det(M):
    M=[r[:] for r in M];n=len(M);s=1;p=1
    for k in range(n):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*(M[-1][-1] if n else 1)
def bmat(n,g):
    i=abs(g)-1;M=I(n)
    if g>0: M[i][i]=2;M[i][i+1]=-1;M[i+1][i]=1;M[i+1][i+1]=0      # y -> (2y_i-y_{i+1}, y_i)
    else: M[i][i]=0;M[i][i+1]=1;M[i+1][i]=-1;M[i+1][i+1]=2
    return M
def burau(n,w):
    B=I(n)
    for g in w: B=mm(B,bmat(n,g))
    return B
alt=lambda y: sum((-1)**i*x for i,x in enumerate(y))
def reg(v): # region coordinates
    r=[];p=0
    for x in v[:-1]: p=x-p;r.append(p)
    return r
def br(v,y): return sum(r*(y[i+1]-y[i]) for i,r in enumerate(reg(v)))
class Link:
    def __init__(s,n,w):
        if n%2==0: w=tuple(w)+(n,);n+=1
        if n==1: n=3;w=(1,2)
        s.n,s.w=n,tuple(w)
        s.B=B=burau(n,w)
        s.N=[[int(i==j)-B[i][j] for j in range(1,n)] for i in range(1,n)]
        s.U,s.V,d=smithlike(s.N);s.d=d;s.nu=n-1-len(d);s.tors=1
        for x in d:s.tors*=abs(x)
        ys=[[0]+[s.V[i][len(d)+k] for i in range(n-1)] for k in range(s.nu)]
        s.K=[[x-alt(y) for x in y] for y in ys]
        for k in s.K: assert alt(k)==0 and all(sum(a*b for a,b in zip(r,k))==x for r,x in zip(B,k))
    # ---- Q, A, T
    def data(s):
        n=s.n;K=s.K;nu=s.nu
        kap=[[ -br(k,[1]+[0]*(n-1))*(-1)**a + br(k,[int(a==b) for b in range(n)]) for a in range(n)] for k in K] # rows on M, zero at e_1
        y=[[x-k[0] for x in k] for k in K]
        s.kap,s.y=kap,y
        L=[];T=I(n);Ti=I(n)
        for g in s.w:
            i=abs(g)-1;e=1 if g>0 else -1
            f=[[T[r][i] for r in range(n)],[T[r][i+1] for r in range(n)]]
            psi=[Ti[i][:],Ti[i+1][:]]
            L.append((e,f,psi));T=mm(T,bmat(n,g));Ti=mm(bmat(n,-g),Ti)
        s.L=L
        s.ru=lambda f:[sum(a*b for a,b in zip(k,f)) for k in kap]
        s.rv=lambda p:[sum(a*b for a,b in zip(p,yy)) for yy in y]
    def Qelt(s):
        q={}
        for e,f,p in s.L:
            U=wedge(s.ru(f[0]),s.ru(f[1]));V=wedge(s.rv(p[0]),s.rv(p[1]))
            for a,x in U.items():
                for b,z in V.items(): q[a,b]=q.get((a,b),0)+e*x*z
        return {k:v for k,v in q.items() if v}
    def DK(s):
        r=len(s.d);U=[row[:] for row in s.U[:r]]+[k[1:] for k in s.kap]
        V=[s.V[i][:r]+[yy[i+1] for yy in s.y] for i in range(s.n-1)]
        P=mm(mm(U,s.N),V)
        for i in range(s.n-1):
            for j in range(s.n-1): assert P[i][j]==(s.d[i] if i==j and i<r else 0)
        dU,dV=det(U),det(V);assert abs(dU)==abs(dV)==1
        c=1
        for x in s.d:c*=x
        return c*dU*dV
    def AT(s):
        """-> A, T as elements; exact"""
        n=s.n;r=len(s.d);m=n-1
        G=[[sum(Fr(s.V[i][k]*s.U[k][j],s.d[k]) for k in range(r)) for j in range(m)] for i in range(m)]
        BiG=[[sum(s.B[i][k+1]*G[k][j] for k in range(m)) for j in range(m)] for i in range(n)]
        def g(f,p):
            v=[sum(BiG[i][j]*f[j+1] for j in range(m)) for i in range(n)]
            return sum(a*b for a,b in zip(p,v))
        A={}
        def ad(E,u,v,c):
            if not c:return
            for a,x in enumerate(u):
                for b,z in enumerate(v):
                    if x and z: E[1<<a,1<<b]=E.get((1<<a,1<<b),0)+c*x*z
        for k in range(n):
            e=[int(k==a) for a in range(n)];ad(A,s.ru(e),s.rv(e),-1)
        R=[(e,f,p,[s.ru(x) for x in f],[s.rv(x) for x in p]) for e,f,p in s.L]
        for e,f,p,u,v in R:
            su=[a+b for a,b in zip(*u)]
            ad(A,su,v[1] if e>0 else v[0],-e)
            ad(A,u[0],v[1],e*g(f[1],p[0]));ad(A,u[1],v[0],e*g(f[0],p[1]))
            ad(A,u[1],v[1],-e*g(f[0],p[0]));ad(A,u[0],v[0],-e*g(f[1],p[1]))
        T={}
        if s.nu>=3:
            GF=[[[sum(BiG[i][j]*x[j+1] for j in range(m)) for i in range(n)] for x in f] for e,f,p in s.L]
            for a,(e,f,p,u,v) in enumerate(R):
                for b,(e2,f2,p2,u2,v2) in enumerate(R):
                    if a==b: continue
                    for al in (0,1):
                        for ga in (0,1):
                            c=sum(x*z for x,z in zip(p[al],GF[b][ga]))
                            if a<b:c+=sum(x*z for x,z in zip(p[al],f2[ga]))
                            if not c:continue
                            X=wmul(wedge(u[al],u[1-al]),lin(u2[1-ga]));Y=wmul(wedge(v2[ga],v[1-al]),lin(v2[1-ga]))
                            for i,x in X.items():
                                for j,z in Y.items(): T[i,j]=T.get((i,j),0)+e*e2*c*x*z
        return A,T
    # ---- R from pi_1(Sigma), with 4x4 unipotent matrices (triple Massey products)
    def R(s):
        n=s.n;nu=s.nu;K=s.K;m=n-1
        hom=[[k[j+1]-k[j] for j in range(m)] for k in K];cyc=[reg(k) for k in K]
        z6=(0,)*6
        def mu(x,y): return (x[0]+y[0],x[1]+y[1],x[2]+y[2],x[3]+y[3]+x[0]*y[1],x[4]+y[4]+x[1]*y[2],x[5]+y[5]+x[0]*y[4]+x[3]*y[2])
        def inv(x):
            a,b,c,ab,bc,abc=x
            return (-a,-b,-c,a*b-ab,b*c-bc,-abc+a*bc+ab*c-a*b*c)
        def push(t):
            t=list(t)
            for g in s.w:
                i=abs(g)-1
                # sigma: y_i->y_i y_{i+1} y_i, y_{i+1}->y_i ; inverse: y_i->y_{i+1}, y_{i+1}->y_{i+1}y_i y_{i+1};  u_i=y_i y_{i+1}
                if g<0:
                    if i>0:t[i-1]=mu(t[i-1],inv(t[i]))
                    if i+1<m:t[i+1]=mu(t[i],t[i+1])
                else:
                    if i>0:t[i-1]=mu(t[i-1],t[i])
                    if i+1<m:t[i+1]=mu(inv(t[i]),t[i+1])
            return t
        # action on H_1
        M=[]
        for j in range(m): M.append([x[0] for x in push([(int(i==j),0,0,0,0,0) for i in range(m)])])
        P=[[M[j][i]-int(i==j) for j in range(m)] for i in range(m)] # row i: relator i abelianised
        for c in cyc: assert all(sum(c[i]*P[i][j] for i in range(m))==0 for j in range(m))
        eta={}
        U,V,d=smithlike(P)
        for a in range(nu):
            for b in range(nu):
                t=[(hom[a][j],hom[b][j],0,0,0,0) for j in range(m)];o=push(t)
                assert all(x[:2]==y[:2] for x,y in zip(o,t))
                rhs=[-x[3] for x in o]
                y=[sum(u*r for u,r in zip(row,rhs)) for row in U]
                assert not any(y[len(d):]),"cup product not zero"
                q=[Fr(y[k],d[k]) for k in range(len(d))]
                eta[a,b]=[sum(V[i][k]*q[k] for k in range(len(d))) for i in range(m)]
        Ms={}
        for a,b,c in itertools.product(range(nu),repeat=3):
            t=[(hom[a][j],hom[b][j],hom[c][j],eta[a,b][j],eta[b,c][j],0) for j in range(m)];o=push(t)
            assert all(x[:5]==y[:5] for x,y in zip(o,t))
            for e in range(nu): Ms[a,b,c,e]=sum(cyc[e][i]*o[i][5] for i in range(m))
        return {(a,b,c,e):SIGN*(Ms[a,b,c,e]-Ms[c,a,b,e])/Fr(3) for a,b,c,e in itertools.product(range(nu),repeat=4)}
SIGN=-1  # fixed once, by R(ab;ab)=+1 for T(3,6): two fibres of the circle bundle have linking number +1
def sgnm(a,b):
    s=0;a>>=1
    while a: s+=bin(a&b).count("1");a>>=1
    return -1 if s&1 else 1
def lin(u): return {1<<i:x for i,x in enumerate(u) if x}
def wmul(X,Y):
    Z={}
    for a,x in X.items():
        for b,y in Y.items():
            if a&b:continue
            Z[a|b]=Z.get(a|b,0)+sgnm(a,b)*x*y
    return Z
def wedge(u,v): return wmul(lin(u),lin(v))
def pmul(X,Y):
    Z={}
    for (a,b),x in X.items():
        for (c,d),y in Y.items():
            if a&c or b&d:continue
            k=(a|c,b|d);Z[k]=Z.get(k,0)+sgnm(a,c)*sgnm(b,d)*x*y
    return {k:v for k,v in Z.items() if v}
def divpow(q,j):
    Z={(0,0):1}
    for k in range(1,j+1): Z={a:Fr(x,k) if isinstance(x,int) and x%k else (x//k if isinstance(x,int) else x/k) for a,x in pmul(Z,q).items()}
    return Z
def top(X,nu): f=(1<<nu)-1;return X.get((f,f),0)
def tensor2elt(R,nu):
    return {((1<<a)|(1<<b),(1<<c)|(1<<d)):R[a,b,c,d] for a in range(nu) for b in range(a+1,nu) for c in range(nu) for d in range(c+1,nu) if R[a,b,c,d]}
# ---------- signatures
def sig_seifert(n,w):
    w=list(w)
    for i in range(1,n): w+=[i,-i]
    loops=[]
    for i in range(1,n):
        pos=[p for p,g in enumerate(w) if abs(g)==i]
        loops+=[(i,a,b) for a,b in zip(pos,pos[1:])]
    e=lambda p:1 if w[p]>0 else -1
    m=len(loops);S=np.zeros((m,m))
    for x,(i,a,b) in enumerate(loops):
        S[x,x]=-(e(a)+e(b))
        for y,(j,c,d) in enumerate(loops):
            if j==i and c==b:S[x,y]=S[y,x]=e(b)
            if j==i+1:
                if a<c<b<d:S[x,y]=S[y,x]=-1
                if c<a<d<b:S[x,y]=S[y,x]=1
    ev=np.linalg.eigvalsh(S);return int((ev>1e-7).sum()-(ev<-1e-7).sum()),int((abs(ev)<=1e-7).sum())
def perm_components(n,w):
    p=list(range(n)) # strand label at position
    for g in w:
        i=abs(g)-1;p[i],p[i+1]=p[i+1],p[i]
    comp=[-1]*n;c=0
    for s in range(n):
        if comp[s]<0:
            x=s
            while comp[x]<0: comp[x]=c;x=p.index(x)
            c+=1
    return comp,c
def crossings(n,w):
    comp,c=perm_components(n,w);cur=comp[:];out=[]
    for g in w:
        i=abs(g)-1;out.append((g,cur[i],cur[i+1]));cur[i],cur[i+1]=cur[i+1],cur[i]
    return out,c
def linking(n,w):
    cr,c=crossings(n,w);L=[[0]*c for _ in range(c)]
    for g,a,b in cr:
        if a!=b:
            e=1 if g>0 else -1;L[a][b]+=e;L[b][a]+=e
    return [[x//2 for x in r] for r in L]
def sig_GL(n,w,rev=()):
    """Gordon-Litherland from the checkerboard surface, with the components in rev reversed.
    Generators: white regions = regions in the even columns 0,2,4,..; black surface connected after inserting letters."""
    w=list(w)
    for i in range(1,n): w+=[i,-i]
    cr,c=crossings(n,w);L=len(w)
    ids={}
    def region(col,t): # region of an even column just before letter t (cyclic)
        if col==0 or col==n: return ids.setdefault((col,0),len(ids))
        pos=[p for p,g in enumerate(w) if abs(g)==col]
        k=sum(1 for p in pos if p<t)%len(pos)
        return ids.setdefault((col,k),len(ids))
    ed=[];mu=0
    for t,(g,a,b) in enumerate(cr):
        i=abs(g);e=1 if g>0 else -1
        par=((a in rev)==(b in rev))  # both strands in the same vertical direction
        if i%2==1: ed.append((region(i-1,t),region(i+1,t),e));mu+= e if par else 0
        else: ed.append((region(i,t),region(i,t+1),-e));mu+= 0 if par else -e
    m=len(ids);G=np.zeros((m,m))
    for a,b,e in ed:
        if a!=b: G[a,b]-=e;G[b,a]-=e;G[a,a]+=e;G[b,b]+=e
    ev=np.linalg.eigvalsh(G);s=int((ev>1e-7).sum()-(ev<-1e-7).sum())
    return s,mu
def rand_word(rng,n,l): return [rng.choice((1,-1))*rng.randint(1,n-1) for _ in range(l)]
def inv(w): return [-g for g in reversed(w)]
