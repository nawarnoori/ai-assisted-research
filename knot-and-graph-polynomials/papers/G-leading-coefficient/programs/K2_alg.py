# Independent implementation of the tensors of K1 (Q, A, T, Top, D) from the text of K1; nothing imported from K1_*.
from fractions import Fraction as F
from itertools import combinations
import subprocess,os
P=2147483629; HERE=os.path.dirname(os.path.abspath(__file__))
def mm(A,B): return [[sum(x*y for x,y in zip(r,c) if x and y) for c in zip(*B)] for r in A]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def bmat(g,n):
    i=abs(g)-1; B=eye(n)              # y -> y-+(y_{i+1}-y_i)(e_i+e_{i+1})
    s=1 if g>0 else -1
    B[i][i]+=s;B[i][i+1]-=s;B[i+1][i]+=s;B[i+1][i+1]-=s; return B
def smith(N):
    """U N V = diag over Z, with integral U,V; returns diag,U,V"""
    m=len(N);A=[r[:] for r in N];U=eye(m);V=eye(m);k=0
    while k<m:
        c=[(abs(A[i][j]),i,j) for i in range(k,m) for j in range(k,m) if A[i][j]]
        if not c: break
        _,i,j=min(c)
        A[k],A[i]=A[i],A[k];U[k],U[i]=U[i],U[k]
        for M in(A,V):
            for r in M:r[k],r[j]=r[j],r[k]
        again=False
        for i in range(k+1,m):
            q=A[i][k]//A[k][k]
            if q:A[i]=[a-q*b for a,b in zip(A[i],A[k])];U[i]=[a-q*b for a,b in zip(U[i],U[k])]
            again|=A[i][k]!=0
        for j in range(k+1,m):
            q=A[k][j]//A[k][k]
            if q:
                for M in(A,V):
                    for r in M:r[j]-=q*r[k]
            again|=A[k][j]!=0
        if not again:k+=1
    return [A[i][i] for i in range(m)],U,V
def det(M):
    M=[[F(x) for x in r] for r in M];n=len(M);d=F(1)
    for k in range(n):
        p=next((i for i in range(k,n) if M[i][k]),None)
        if p is None:return 0
        if p!=k:M[k],M[p]=M[p],M[k];d=-d
        d*=M[k][k]
        for i in range(k+1,n):
            f=M[i][k]/M[k][k]
            if f:M[i]=[a-f*b for a,b in zip(M[i],M[k])]
    return int(d) if d.denominator==1 else d
# elements of Lambda(K*) x Lambda(K*): dict (maskI,maskJ)->value ; vectors are lists of values on the bases
def sh(a,b):
    s=0;b0=b
    while a:
        l=a&-a;a^=l;s+=bin(b0&(l-1)).count('1')
    return -1 if s&1 else 1
def emul(X,Y):
    o={}
    for (a,b),x in X.items():
        for (c,d),y in Y.items():
            if a&c or b&d:continue
            k=(a|c,b|d);o[k]=o.get(k,0)+sh(a,c)*sh(b,d)*x*y
    return {k:v for k,v in o.items() if v}
def add(X,Y,c=1):
    for k,v in Y.items():
        X[k]=X.get(k,0)+c*v
def pair(f,psi): return {(1<<i,1<<j):x*y for i,x in enumerate(f) if x for j,y in enumerate(psi) if y}
def Xpow(X,j):
    r={(0,0):F(1)}
    for k in range(1,j+1): r={q:F(v)/k for q,v in emul(r,X).items()}
    return r
class L:
    def __init__(s,w,n,odd_part=True):
        s.w,s.n=w,n;pre=[eye(n)];inv=[eye(n)]
        for g in w:pre.append(mm(pre[-1],bmat(g,n)));inv.append(mm(bmat(-g,n),inv[-1]))
        B=s.B=pre[-1];m=n-1
        N=[[int(i==j)-B[i][j] for j in range(1,n)] for i in range(1,n)]
        d,U,V=smith(N);s.nu=nu=sum(z==0 for z in d);r=m-nu
        C=1
        for z in d[:r]:C*=z
        s.D=C*det(U)*det(V);s.T=abs(C)
        s.kap=[[0]+U[r+a] for a in range(nu)];s.y=[[0]+[V[i][r+a] for i in range(m)] for a in range(nu)]
        G=[[0]*n for _ in range(n)]
        if odd_part and nu%2:
            dinv=[pow(z%P,-1,P) for z in d[:r]]
            for i in range(m):
                for j in range(m):G[i+1][j+1]=sum(V[i][a]*dinv[a]*U[a][j] for a in range(r))%P
            s.BG=[[z%P for z in q] for q in mm(B,G)]
        s.lt=[]
        for g,b,bi in zip(w,pre,inv):
            i=abs(g)-1;f=[[b[k][i+a] for k in range(n)] for a in(0,1)];p=[bi[i],bi[i+1]]
            s.lt.append((1 if g>0 else -1,f,p))
    def ev(s,f,p,kap=None,ys=None):
        kap=kap or s.kap;ys=ys or s.y
        return [sum(a*b for a,b in zip(k,f)) for k in kap],[sum(a*b for a,b in zip(p,y)) for y in ys]
    def Q(s,kap=None,ys=None):
        X={}
        for e,f,p in s.lt:
            a=pair(*s.ev(f[0],p[0],kap,ys));b=pair(*s.ev(f[1],p[1],kap,ys));add(X,emul(a,b),e)
        return {k:v for k,v in X.items() if v}
    def top(s,X): return X.get(((1<<s.nu)-1,)*2,0)
    def lead_even(s): return s.D*s.top(Xpow(s.Q(),s.nu//2))
    def AT(s):
        n=s.n;A={};g=lambda f,p:sum(p[i]*sum(s.BG[i][j]*f[j] for j in range(n)) for i in range(n))%P
        for m in range(1,n):
            e=[int(i==m) for i in range(n)];add(A,pair(*s.ev(e,e)),-1)
        E=[];
        for e,f,p in s.lt:
            fe=[s.ev(f[a],p[a])[0] for a in(0,1)];pe=[s.ev(f[a],p[a])[1] for a in(0,1)];E.append((fe,pe))
            su=[a+b for a,b in zip(*fe)]
            add(A,pair(su,pe[1] if e>0 else pe[0]),-e)
            for a in(0,1):
                add(A,pair(fe[a],pe[1-a]),e*g(f[1-a],p[a]));add(A,pair(fe[1-a],pe[1-a]),-e*g(f[a],p[a]))
        T={}
        if s.nu>=3:
            BG=s.BG
            pB=[[[sum(p[i]*BG[i][j] for i in range(n))%P for j in range(n)] for p in pp] for _,_,pp in s.lt]
            for u,(e,f,p) in enumerate(s.lt):
                for a in(0,1):
                    R={}
                    # collect sum over (v,b) of Gamma * psi_b^v * (f_b' psi_b')^v
                    for v,(e2,f2,p2) in enumerate(s.lt):
                        for b in(0,1):
                            c=sum(pB[u][a][j]*f2[b][j] for j in range(n))
                            if u<v:c+=sum(x*y for x,y in zip(p[a],f2[b]))
                            c=c*e2%P
                            if c:
                                fe,pe=E[v];add(R,emul(pair(E[u][0][a],pe[b]),pair(fe[1-b],pe[1-b])),c)
                    add(T,emul({k:v%P for k,v in R.items()},pair(E[u][0][1-a],E[u][1][1-a])),e)
        m=lambda X:{k:v%P for k,v in X.items() if v%P}
        return m(A),m(T)
    def lead_odd(s):
        j=(s.nu+1)//2;A,T=s.AT();Q=s.Q()
        ip=lambda X:{k:v.numerator*pow(v.denominator,-1,P)%P for k,v in X.items()}
        a=s.top(emul(ip(Xpow(Q,j-1)),A));b=s.top(emul(ip(Xpow(Q,j-2)),T)) if j>=2 else 0
        return int(-s.D*(a+b))%P,a%P,b%P
def goeritz_signature(w,n):
    """signature through the Goeritz matrix of the closed braid diagram (Gordon-Litherland); white = even columns"""
    m=len(w);ids={};reg={}
    pos={k:[a for a,g in enumerate(w) if abs(g)==k] for k in range(1,n)}
    def region(k,a):              # region of column k just after height a-1/2 (between letters)
        if k<=0 or k>=n or not pos[k]:return (k,0)
        c=sum(q<a for q in pos[k]);return (k,c%len(pos[k]))
    V={};E=[];mu=0
    for a,g in enumerate(w):
        k=abs(g);e=1 if g>0 else -1
        if k%2: x,y=region(k-1,a),region(k+1,a);E.append((x,y,e));mu+=e
        else: E.append((region(k,a),region(k,a+1),-e))
    for k in range(0,n+1,2):
        for c in range(max(1,len(pos[k]) if 0<k<n else 1)):V[(k,c)]=len(V)
    M=[[F(0)]*len(V) for _ in V]
    for x,y,e in E:
        i,j=V[x],V[y]
        if i!=j:M[i][i]+=e;M[j][j]+=e;M[i][j]-=e;M[j][i]-=e
    p,q=inertia(M);return p,q,mu
def inertia(M):
    M=[r[:] for r in M];act=list(range(len(M)));p=q=0
    while act:
        k=next((i for i in act if M[i][i]),None)
        if k is None:
            z=next(((i,j) for i in act for j in act if M[i][j]),None)
            if z is None:break
            i,j=z
            for c in act:M[i][c]+=M[j][c]
            for c in act:M[c][i]+=M[c][j]
            k=i
        if M[k][k]>0:p+=1
        else:q+=1
        act.remove(k)
        for i in act:
            f=M[i][k]/M[k][k]
            if f:
                for c in act:M[i][c]-=f*M[k][c]
    return p,q
class Jones:
    def __init__(s):
        s.p=subprocess.Popen([HERE+'/K2_jones'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True);s.I=int(s.p.stdout.readline().split()[1])
    def __call__(s,w,n,X):
        s.p.stdin.write(f"{n} {X} {len(w)} {' '.join(map(str,w))}\n");s.p.stdin.flush();return [int(z) for z in s.p.stdout.readline().split()]
def inv(w): return [-g for g in reversed(w)]
def sgn(z): return z if z<P//2 else z-P
