import random, itertools
from math import comb
random.seed(7)
def vals2(L):  # invariant factors by plain integer elimination
    a=[r[:] for r in L]; out=[]; n=len(a); s=0
    while s<n:
        nz=[(abs(a[i][j]),i,j) for i in range(s,n) for j in range(s,n) if a[i][j]]
        if not nz: out+= [0]*(n-s); break
        _,i,j=min(nz); a[s],a[i]=a[i],a[s]
        for r in a: r[s],r[j]=r[j],r[s]
        p=a[s][s]; ok=True
        for i in range(s+1,n):
            q=a[i][s]//p
            if q: a[i]=[x-q*y for x,y in zip(a[i],a[s])]
            if a[i][s]: ok=False
        for j in range(s+1,n):
            q=a[s][j]//p
            if q:
                for r in a: r[j]-=q*r[s]
            if a[s][j]: ok=False
        if ok:
            bad=[(i) for i in range(s+1,n) for j in range(s+1,n) if a[i][j]%p]
            if bad: a[s]=[x+y for x,y in zip(a[s],a[bad[0]])]
            else: out.append(abs(p)); s+=1
    return out
def lap(n,E):
    L=[[0]*n for _ in range(n)]
    for a,b in E:
        if a!=b: L[a][a]+=1;L[b][b]+=1;L[a][b]-=1;L[b][a]-=1
    return [r[1:] for r in L[1:]]
def table(n,E):  # connected graphs only: counts by components and edges through subsets of vertices
    full=(1<<n)-1; ne=[0]*(1<<n)
    for S in range(1<<n): ne[S]=sum(1 for a,b in E if S>>a&1 and S>>b&1)
    m=len(E); allp=lambda k:[comb(k,i) for i in range(k+1)]
    def mul(p,q):
        r=[0]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            if x:
                for j,y in enumerate(q): r[i+j]+=x*y
        return r
    conn=[None]*(1<<n)
    for S in range(1,1<<n):
        low=S&-S; rest=S^low; r=allp(ne[S]); T=rest
        while T:           # component of the lowest vertex is S minus T, T not empty
            q=mul(conn[S^T],allp(ne[T]))
            for i,x in enumerate(q): r[i]-=x
            T=(T-1)&rest
        conn[S]=r
    F=[{0:[1]}]; N={}
    for k in range(1,n+1):
        G={}
        for S in range(1,1<<n):
            if bin(S).count('1')<k: continue
            if k!=1 and S!=full and k==n: continue
            low=S&-S; rest=S^low; r=[0]*(ne[S]+1); T=rest
            while True:
                if T in F[-1]:
                    for i,x in enumerate(mul(conn[S^T],F[-1][T])): r[i]+=x
                if T==0: break
                T=(T-1)&rest
            G[S]=r
        for e,x in enumerate(G[full]):
            if x: N[k-1,e-n+k]=x
        F.append(G)
    assert sum(N.values())==2**m; return N
def S(N,k,i): return sum(comb(m,i)*N.get((k-m,m),0) for m in range(k+1))
def v2(x):
    if x==0: return 99
    return (x&-x).bit_length()-1
def report(name,N,inv):
    b=sum(1 for h in inv if h%2==0)
    bad=[(k,i) for k in range(b+1) for i in range(k+1) if k+i<b and v2(S(N,k,i))<b-k-i]
    lv=[k for k in range(b) if v2(S(N,k,0))<b-k]
    print(name,'K',[h for h in inv if h!=1],'b',b,'N10,N01',N.get((1,0),0),N.get((0,1),0),'LV fails at',lv,'Theorem B fails at',bad)
Kn=lambda n:(n,list(itertools.combinations(range(n),2)))
Kab=lambda a,b:(a+b,[(i,a+j) for i in range(a) for j in range(b)])
pet=(10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])
cube=(8,[(i,i^(1<<j)) for i in range(8) for j in range(3) if i<i^(1<<j)])
octa=(6,[(i,j) for i,j in itertools.combinations(range(6),2) if i+j!=5])
special=(11,[(6,5),(3,5),(1,2),(8,6),(5,7),(1,10),(4,5),(6,0),(1,4),(2,10),(4,8),(10,3),(4,0),(5,9),(8,7),(6,2),(8,2),(4,2),(8,9),(3,4),(6,3),(1,6),(7,2),(8,3),(9,0),(1,0),(10,7),(7,9),(7,6),(2,5)])
for name,(n,E) in {'K4':Kn(4),'K5':Kn(5),'K33':Kab(3,3),'K6':Kn(6),'K8':Kn(8),'K44':Kab(4,4),'Petersen':pet,'cube':cube,'octahedron':octa,'special':special}.items():
    N=table(n,E); report(name,N,vals2(lap(n,E)))
    if name=='special': print('   f_k',[S(N,k,0) for k in range(6)],' S_{2,1}=',S(N,2,1),' degree 2:',[N.get((2-m,m),0) for m in range(3)])
# matroids given by a totally unimodular matrix: R10 and the cocycle matroid of K5
def mat_report(name,M):
    r=len(M); n=len(M[0]); N={}
    from fractions import Fraction
    def rank(cols):
        a=[[Fraction(M[i][j]) for j in cols] for i in range(r)]; k=0
        for c in range(len(cols)):
            p=next((i for i in range(k,r) if a[i][c]),None)
            if p is None: continue
            a[k],a[p]=a[p],a[k]
            for i in range(k+1,r):
                if a[i][c]: f=a[i][c]/a[k][c]; a[i]=[x-f*y for x,y in zip(a[i],a[k])]
            k+=1
        return k
    for s in range(1<<n):
        c=[j for j in range(n) if s>>j&1]; k=rank(c); N[r-k,len(c)-k]=N.get((r-k,len(c)-k),0)+1
    report(name,N,vals2([[sum(x*y for x,y in zip(u,v)) for v in M] for u in M]))
A=[[-1,1,0,0,1],[1,-1,1,0,0],[0,1,-1,1,0],[0,0,1,-1,1],[1,0,0,1,-1]]
mat_report('R10',[[int(i==j) for j in range(5)]+A[i] for i in range(5)])
n,E=Kn(5); D=[]  # cycle matroid of K5 as [I|B]; the dual is [-B^T|I]
tree=[e for e in E if e[0]==0]; co=[e for e in E if e[0]!=0]
B=[[ (1 if e==(t[1],x) else 0) for e in co] for t in tree for x in [0]]
B=[[(-1 if e[0]==t[1] else 1 if e[1]==t[1] else 0) for e in co] for t in tree]
mat_report('K5 again',[[int(i==j) for j in range(4)]+B[i] for i in range(4)])
mat_report('dual of K5',[[-B[i][j] for i in range(4)]+[int(j==k) for k in range(6)] for j in range(6)])
# formulas of Section 7(a) on random graphs, exact in integer points; both forms of the difference
def R(n,E,u,v):
    def comps(n,A):
        p=list(range(n))
        def f(x):
            while p[x]!=x: x=p[x]
            return x
        k=n
        for a,b in A:
            a,b=f(a),f(b)
            if a!=b: p[a]=b;k-=1
        return k
    k0=comps(n,E); t=0
    for s in range(1<<len(E)):
        A=[e for i,e in enumerate(E) if s>>i&1]; k=comps(n,A); t+=u**(k-k0)*v**(len(A)-n+k)
    return t
def cl(n,A):
    p=list(range(n))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for a,b in A:
        a,b=f(a),f(b)
        if a!=b: p[a]=b
    return [f(x) for x in range(n)]
cnt=0
while cnt<150:
    n=random.randint(3,6); m=random.randint(n-1,8); E=[(random.randrange(n),random.randrange(n)) for _ in range(m)]
    if len(set(cl(n,E)))>1: continue
    u,v=random.choice([x for x in range(-7,8) if x]),random.choice([x for x in range(-7,8) if x]); cnt+=1
    C=D=Y=0
    for s in range(1<<m):
        A=[e for i,e in enumerate(E) if s>>i&1]; f=cl(n,A); k=len(set(f)); c=k-1; mm=len(A)-n+k; j=len({f[0],f[1],f[2]})
        if j==1: C+=u**c*v**mm
        elif j==3: D+=u**(c-2)*v**mm
        else: Y+=u**(c-1)*v**mm
    con=lambda E,p,q:[tuple(p if x==q else x for x in e) for e in E]
    drop=lambda n,E:(n-1,E)
    def quot(E,ident):
        E2=[tuple(ident.get(x,x) for x in e) for e in E]; vs=sorted(set(ident.get(x,x) for x in range(n))); ix={x:i for i,x in enumerate(vs)}
        return len(vs),[(ix[a],ix[b]) for a,b in E2]
    RG=R(n,E+[(0,1),(1,2),(0,2)],u,v); RH=R(n+1,E+[(0,n),(1,n),(2,n)],u,v)
    assert RG==(1+v)**3*C+(u*u+3*u+3+v)*D+(1+v)*(u+v+2)*Y
    assert RH==(v*v+3*v+3+u)*C+(1+u)**3*D+(1+u)*(u+v+2)*Y
    assert R(n,E,u,v)==C+u*u*D+u*Y
    assert R(*quot(E,{1:0,2:0}),u,v)==v*v*C+D+v*Y
    assert sum(R(*quot(E,i),u,v) for i in ({1:0},{2:1},{2:0}))==3*v*C+3*u*D+(u*v+2)*Y
    assert RH-RG==((u-v)+(1-v*v)*(2+v))*C+((u-v)-(1-u*u)*(2+u))*D+(u-v)*(u+v+2)*Y
    # steps (b), (c): double an edge / subdivide it
    a,b=E[0]
    if a!=b:
        rest=E[1:]; conn=len(set(cl(n,rest)))==1
        par=R(n,E+[(a,b)],u,v); G1=R(n,rest,u,v); G2=R(*quot(rest,{b:a}),u,v)
        assert par==(G1+(2+v)*G2 if conn else (u+v+2)*G1)
        ser=R(n+1,rest+[(a,n),(n,b)],u,v)
        assert ser==(G2+(2+u)*G1 if conn else (1+u)**2*G2)
print('Section 7(a),(b),(c): all identities hold on',cnt,'random graphs')
# arithmetic examples of Section 8
def c(N,j): 
    s=0
    for (cc,m),x in N.items():
        r=j-cc
        if r<0: continue
        s+=(-1)**cc*x*(int(r==0) if m==0 else (comb(r-1,m-1) if r>=m else 0))
    return s
def lists(N,b):
    kmax=max(b,max(a+m for a,m in N))
    T4=[(cc,k-cc) for k in range(kmax+1) for cc in range(k+1) if 2*k<b and v2(N.get((cc,k-cc),0))<b-2*k]
    F=[j for j in range(b) if v2(c(N,j))<b-j]; NR=[k for k in range(b) if v2(S(N,k,0))<b-k]
    sg=[k for k in range(b) if v2(sum((-1)**cc*N.get((cc,k-cc),0) for cc in range(k+1)))<b-k]
    TB=[(k,i) for k in range(b) for i in range(k+1) if k+i<b and v2(S(N,k,i))<b-k-i]
    return f'violations: Theorem 4 {T4}, remark c_j at j={F}, Noble-Royle at k={NR}, signed sums at k={sg}, Theorem B {TB}'
e2={(0,0):16,(1,0):4,(0,1):4,(1,1):1,(2,0):1}
print('U8 k=2 example, other numbers 0:',lists(e2,4)); e2[0,3]=1; print('   with N[0,3]=1:',lists(e2,4))
e3={(0,0):64,(1,2):1,(3,0):-1}
print('U8 k=3 example, other numbers 0:',lists(e3,6)); e3[4,0]=1; e3[1,3]=-1; print('   with N[4,0]=1,N[1,3]=-1:',lists(e3,6))
