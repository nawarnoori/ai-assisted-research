"""Corollary 2.2: lim = i^(sigma+1)(|Tors|-6 Delta''(1)) for nullity 1. Delta from Fox calculus on pi_1(Sigma) (open book), as power series in h=T-1 up to h^5.
minor(i,j) of the Fox matrix = +-T^k Delta (T^{h_j}-1)(T^{c_i}-1)/(T-1)^2 . Usage: seed seconds"""
from R11_lib import *
import sys,time
rng=random.Random(int(sys.argv[1]));T0=time.time();LIM=float(sys.argv[2]);D=5
def sm(a,b):
    r=[0]*D
    for i,x in enumerate(a):
        if x:
            for k in range(D-i): r[i+k]+=x*b[k]
    return r
def sa(a,b,c=1): return [x+c*y for x,y in zip(a,b)]
def tp(k):
    r=[1]+[0]*(D-1)
    for i in range(1,D): r[i]=r[i-1]*(k-i+1)//i if (r[i-1]*(k-i+1))%i==0 else None
    return r
def sdet(M):
    n=len(M)
    if n==0:return [1]+[0]*(D-1)
    t=[0]*D
    for q in itertools.permutations(range(n)):
        s=(-1)**sum(q[i]>q[k] for i in range(n) for k in range(i+1,n));x=[s]+[0]*(D-1)
        for i in range(n):
            x=sm(x,M[i][q[i]])
            if not any(x):break
        t=sa(t,x)
    return t
cnt=bad=skip=nz=torsbad=0
while time.time()-T0<LIM:
    n=rng.choice((3,5,5,5));w=rand_word(rng,n,rng.randint(4,20))
    if rng.random()<.5: w=[x for g in w[:7] for x in (g,g)]
    l=Link(n,w)
    if l.nu!=1:continue
    k=l.K[0];m=n-1;h=[k[j+1]-k[j] for j in range(m)];c=reg(k)
    mu=lambda x,y:(x[0]+y[0],[sa(a,sm(tp(x[0]),b)) for a,b in zip(x[1],y[1])])
    iv=lambda x:(-x[0],[[-z for z in sm(tp(-x[0]),a)] for a in x[1]])
    t=[(h[j],[[int(i==j and q==0) for q in range(D)] for i in range(m)]) for j in range(m)];t0=list(t)
    for g in l.w:
        i=abs(g)-1
        if g<0:
            if i>0:t[i-1]=mu(t[i-1],iv(t[i]))
            if i+1<m:t[i+1]=mu(t[i],t[i+1])
        else:
            if i>0:t[i-1]=mu(t[i-1],t[i])
            if i+1<m:t[i+1]=mu(iv(t[i]),t[i+1])
    assert all(a[0]==b[0] for a,b in zip(t,t0))
    J=[[sa(t[i][1][j],t0[i][1][j],-1) for j in range(m)] for i in range(m)]
    i=next((i for i in range(m) if c[i]),None);j=next((j for j in range(m) if h[j]),None)
    X=sdet([[J[a][b] for b in range(m) if b!=j] for a in range(m) if a!=i])
    f=lambda a:[Fr(x) for x in tp(a)[1:4]]      # (T^a-1)/h
    def sdiv(a,b):
        q=[]
        for k0 in range(3): q.append((a[k0]-sum(q[r]*b[k0-r] for r in range(k0)))/b[0])
        return q
    q=sdiv(sdiv(X,f(h[j])),f(c[i]))
    if q[0]<0:q=[-x for x in q]
    if q[0]!=l.tors: torsbad+=1;print("Delta(1)!=Tors",n,w,q,l.tors);continue
    # T^a Delta_sym: Delta_sym = d0 + d2 h^2/2 + ..., with derivative 0 at 1
    a=q[1]/q[0];d2=2*(q[2]-a*q[1]+q[0]*a*(a+1)/2)
    L=limit(jones([(n,w)])[0],1);s=sig_seifert(n,w)[0];cnt+=1;nz+=d2!=0
    if L!=ipow(s+1,l.tors-6*d2): bad+=1;print("FAIL",n,w,L,s,l.tors,d2)
print("links",cnt,"Delta''(1)!=0:",nz,"failures",bad,"Delta(1)!=|Tors|:",torsbad)
