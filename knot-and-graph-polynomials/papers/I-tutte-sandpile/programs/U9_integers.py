"""Theorem A over Z on random plane multigraphs, tested straight from the definition (no sweep).
Planar by construction: triangulations by vertex insertion and flips, then deletions, doubled edges, loops, subdivisions.
Control: the same test must fail for K5 and for graphs made from K5."""
import random, sys, time
def snf(M):
    M=[r[:] for r in M]; n=len(M); d=[]
    for s in range(n):
        while True:
            piv=min(((abs(M[i][j]),i,j) for i in range(s,n) for j in range(s,n) if M[i][j]),default=None)
            if piv is None: return d+[0]*(n-s)
            _,i,j=piv; M[s],M[i]=M[i],M[s]
            for r in M: r[s],r[j]=r[j],r[s]
            p=M[s][s]; done=True
            for i in range(s+1,n):
                q=M[i][s]//p
                if q: M[i]=[a-q*b for a,b in zip(M[i],M[s])]
                done&=M[i][s]==0
            for j in range(s+1,n):
                q=M[s][j]//p
                if q:
                    for r in M: r[j]-=q*r[s]
                done&=M[s][j]==0
            if not done: continue
            bad=next((i for i in range(s+1,n) if any(x%p for x in M[i][s+1:])),None)
            if bad is None: d.append(abs(p)); break
            M[s]=[a+b for a,b in zip(M[s],M[bad])]
    return d
def numbers(v,E):
    st={tuple(range(v)):{0:1}}
    for a,b,w in E:
        new={k:dict(p) for k,p in st.items()}
        if w:
            for k,p in st.items():
                x,y=k[a],k[b]
                if x==y: k2,s=k,1
                else:
                    lo,hi=min(x,y),max(x,y); k2=tuple(lo if z==hi else z for z in k); s=0
                q=new.setdefault(k2,{})
                for m,c in p.items(): q[m+s]=q.get(m+s,0)+w*c
        st=new
    out={}
    for k,p in st.items():
        c=len(set(k))-1
        for m,z in p.items(): out[c,m]=out.get((c,m),0)+z
    return out
def test(v,E):
    L=[[0]*v for _ in range(v)]
    for a,b,w in E:
        if a!=b: L[a][a]+=w;L[b][b]+=w;L[a][b]-=w;L[b][a]-=w
    d=snf([r[1:] for r in L[1:]]); N=numbers(v,E); fail=[]; non={}
    for (c,m),z in N.items():
        j=c+m
        if j==0 or 2*j>=v-1: continue
        f=1
        for h in d[:v-1-2*j]: f*=h
        if f!=1:
            non[j]=non.get(j,0)+1
            if (z!=0 if f==0 else z%f): fail.append((c,m,z,f))
    if N.get((0,0),0)**2!=(lambda p:p*p)(__import__('math').prod(d)): fail.append('kirchhoff')
    return fail,non,d
def planar(rnd):
    v=rnd.randint(4,8); F=[(0,1,2),(0,2,1)]
    for x in range(3,v):
        a,b,c=F.pop(rnd.randrange(len(F))); F+=[(a,b,x),(b,c,x),(c,a,x)]
    for _ in range(rnd.randint(0,3*v)):
        i=rnd.randrange(len(F)); k=rnd.randrange(3); a,b,c=F[i][k],F[i][(k+1)%3],F[i][(k+2)%3]
        j=next((j for j in range(len(F)) if j!=i and any((F[j][l],F[j][(l+1)%3])==(b,a) for l in range(3))),None)
        if j is None: continue
        l=next(l for l in range(3) if (F[j][l],F[j][(l+1)%3])==(b,a)); e=F[j][(l+2)%3]
        if e==c or e in(a,b): continue   # flip; a doubled edge would still be plane
        for z in sorted((i,j),reverse=True): F.pop(z)
        F+=[(a,e,c),(e,b,c)]
    E=[(f[k],f[(k+1)%3]) for f in F for k in range(3) if f[k]<f[(k+1)%3]]
    assert len(E)==3*v-6
    E=[e for e in E if rnd.random()<0.85]; out=[]
    for e in E: out+= [e]*rnd.choice([1,1,1,1,2])
    for _ in range(rnd.choice([0,0,1,2])): x=rnd.randrange(v); out.append((x,x))
    return v,out
def conn(v,E):
    s={0}
    while True:
        n={y for a,b in E for x,y in((a,b),(b,a)) if x in s}-s
        if not n: return len(s)==v
        s|=n
rnd=random.Random(20261227); t=time.time(); lim=float(sys.argv[1]); cnt=0; tot={}; graphs=0; fails=0; disc=0; w1=0
while time.time()-t<lim:
    v,E=planar(rnd)
    if not conn(v,E): continue
    p=rnd.choice([2,3,5,7]); mode=rnd.randrange(4)
    # weights with one class of vertices or edges scaled make large ideals frequent
    pot=[rnd.choice([0,0,1]) for _ in range(v)]
    W=[(a,b,{0:1,1:rnd.choice([1,-1]),2:rnd.randint(-4,4),3:rnd.choice([0,p,-p,p*p,2*p,1])}[mode]) for a,b in E]
    f,non,d=test(v,W); cnt+=1
    if non: graphs+=1; w1+=mode==0
    for j,c in non.items(): tot[j]=tot.get(j,0)+c
    if f: fails+=1; print('FAIL',v,W,f,d)
print('planar graphs over Z:',cnt,'; with a proper ideal for some c+m>=1:',graphs,'(all weights 1:',w1,'); pairs by c+m:',dict(sorted(tot.items())),'; failures',fails)
K5=[(a,b,1) for a in range(5) for b in range(a)]
print('control K5:',test(5,K5)[0]); print('control K5 weights p-perturbed:',test(5,[(a,b,1+5*i) for i,(a,b,_) in enumerate(K5)])[0])
