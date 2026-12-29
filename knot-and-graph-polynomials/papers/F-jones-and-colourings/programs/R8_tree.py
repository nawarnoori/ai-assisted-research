# Theorem A for arborescent links (pretzel, Montesinos, plumbing trees), exact integer series, no braids.
# A tree with integer weights gives a link; H is the cokernel of (weights on the diagonal, 1 for each edge).
# A tangle is a[0] + b*Gamma with Gamma = -s[inf], Gamma^2 = x Gamma in horizontal sums.
import random,sys,collections
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); T=9
def mul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(T)]
def add(a,b): return [x+y for x,y in zip(a,b)]
def sh(a): return [0]+a[:-1]
one=[1]+[0]*(T-1); zero=[0]*T; t=[-1,1]+[0]*(T-2); ti=[-1]*T
def phi(m):
    r=[];c=m
    for a in range(T): r.append((-1)**a*c); c=c*(m-a-1)//(a+2)
    return r
def hsum(A,B): # (a1+b1 G)(a2+b2 G)
    return (mul(A[0],B[0]), add(add(mul(A[0],B[1]),mul(A[1],B[0])),sh(mul(A[1],B[1]))))
def rot(A): return (A[1],mul(ti,A[0]))
def series(ch,w,v):
    F=(one,[-x for x in phi(w[v])])
    for c in ch[v]: F=hsum(F,rot(series(ch,w,c)))
    return F
def val(x,p,cap):
    if x==0: return cap
    k=0
    while x%p==0 and k<cap: x//=p;k+=1
    return k
def smith(A,p,cap):
    q=p**cap;A=[[x%q for x in r] for r in A];n=len(A);out=[]
    for k in range(n):
        v,i0,j0=min((val(A[i][j],p,cap),i,j) for i in range(k,n) for j in range(k,n))
        if v==cap: return out+[cap]*(n-k)
        out.append(v);A[k],A[i0]=A[i0],A[k]
        for r in A: r[k],r[j0]=r[j0],r[k]
        iu=pow(A[k][k]//p**v,-1,q)
        for i in range(k+1,n):
            f=A[i][k]//p**v*iu%q
            if f: A[i]=[(x-f*y)%q for x,y in zip(A[i],A[k])]
    return out
CAP=60; st=collections.Counter(); bad=0; badc0=0
for _ in range(N):
    typ=random.randrange(3)
    if typ==0: k=random.randrange(4,11); par=[None]+[0]*(k-1)                 # pretzel links
    elif typ==1:                                                               # Montesinos-type: legs of length 1-3
        par=[None]
        for _ in range(random.randrange(3,8)):
            q=0
            for _ in range(random.randrange(1,4)): par.append(q); q=len(par)-1
    else: par=[None]+[random.randrange(0,i) for i in range(1,random.randrange(4,13))]
    n=len(par); ch=[[c for c in range(n) if par[c]==v] for v in range(n)]
    w=[random.choice([-1,1])*random.choice([0,3,3,6,9,9,18,27,27,45,81,162,243,2187,1,2]) if random.random()<.95 else random.randrange(-9,10) for _ in range(n)]
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        A[i][i]=w[i]
        if par[i] is not None: A[i][par[i]]=A[par[i]][i]=1
    a,b=series(ch,w,0); c=add(sh(a),mul(b,t))
    e=smith(A,3,CAP); d=sum(x>0 for x in e)
    if (CAP in e and c[0]!=0) or (CAP not in e and val(c[0],3,10**6)!=sum(e)): badc0+=1
    if d>=4: st['d3>=4']+=1
    if sum(x>=2 for x in e)>=3 and d>=4: st['d3>=4 and three factors divisible by 9']+=1
    if CAP in e: st['infinite H']+=1
    for j in range(1,min(d//2,T-1)+1):
        E=e[:n-2*j]; st[f'j={j} pairs']+=1
        if CAP in E:
            if c[j]!=0: bad+=1; print('FAIL inf',w,par)
            continue
        P=sum(E); vc=val(c[j],3,10**6) if c[j] else 10**6
        if vc<P+1: bad+=1; print('FAIL',w,par,j,e,vc)
        if P>d-2*j: st[f'j={j} stronger than 1.7']+=1; st[f'j={j} stronger, attained']+=(vc==P+1)
print('failures',bad,'| c_0 against |H| at 3 wrong:',badc0)
for k in sorted(st): print(k,st[k])
