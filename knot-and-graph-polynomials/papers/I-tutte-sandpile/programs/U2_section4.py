"""Section 4 of U1 with a parameter: numbers modulo a large prime P at random x (t=x-1) and
random independent weights. (a) Reidemeister II moves on weighted graphs, both shadings;
(b) operator identity 1+gh = Lambda(b)(1-x g/(1+gx) P_i); (c) the trace identity, up to one
global sign; (d) coker N = coker L_0 for weights +-1 by invariant factors, both shadings;
(e) L_0 under the shaded-face move."""
import random
from itertools import combinations
P=(1<<61)-1; inv=lambda a: pow(a,P-2,P)
R=random.Random(2)
def cc(n,ed):
    l=list(range(n))
    for a,b in ed:
        x,y=l[a],l[b]
        if x!=y: l=[x if z==y else z for z in l]
    return len(set(l))
def F(n,ed,w,x):
    t=(x-1)%P; r=n-cc(n,ed); tot=0
    for s in range(1<<len(ed)):
        A=[i for i in range(len(ed)) if s>>i&1]; k=cc(n,[ed[i] for i in A]); c=k-(n-r); m=len(A)-n+k
        z=pow(inv(t),c,P)*pow(x,c+m,P)%P
        for i in A: z=z*w[i]%P
        tot+=z
    return tot%P
def smith(a):
    a=[r[:] for r in a]; n=len(a); d=[]
    for s in range(n):
        while True:
            c=[(abs(a[i][j]),i,j) for i in range(s,n) for j in range(s,n) if a[i][j]]
            if not c: return d+[0]*(n-s)
            _,i,j=min(c); a[s],a[i]=a[i],a[s]
            for r in a: r[s],r[j]=r[j],r[s]
            p=a[s][s]
            for i in range(s+1,n):
                q=a[i][s]//p; a[i]=[u-q*v for u,v in zip(a[i],a[s])]
            for j in range(s+1,n):
                q=a[s][j]//p
                for r in a: r[j]-=q*r[s]
            if any(a[i][s] or a[s][i] for i in range(s+1,n)): continue
            b=next((i for i in range(s+1,n) for j in range(s+1,n) if a[i][j]%p),None)
            if b is None: d.append(abs(p)); break
            a[s]=[u+v for u,v in zip(a[s],a[b])]
    return d
def lap(n,ed,w):
    L=[[0]*n for _ in range(n)]
    for (a,b),z in zip(ed,w):
        L[a][a]+=z;L[b][b]+=z;L[a][b]-=z;L[b][a]-=z
    return [r[1:] for r in L[1:]]
nt=lambda d:[z for z in d if z!=1]
# (a),(e)
cnt=0
for _ in range(200):
    n=R.randint(1,5); ed=[(R.randrange(i),i) for i in range(1,n)]+[(R.randrange(n),R.randrange(n)) for _ in range(R.randint(1,4))]
    w=[R.randrange(1,P) for _ in ed]; x=R.randrange(2,P); t=(x-1)%P; f=F(n,ed,w,x); w1,w2=inv((1-x)%P),P-1
    a,b=R.randrange(n),R.randrange(n)
    assert F(n,ed+[(a,b),(a,b)],w+[w1,w2],x)==f
    z=R.randrange(n); e2=[tuple(n if v==z and R.random()<.5 else v for v in e) for e in ed]+[(n+1,z),(n+1,n)]
    assert F(n+2,e2,w+[w1,w2],x)*t%P==f
    s=[R.choice([1,-1]) for _ in ed]
    assert nt(smith(lap(n,ed,s)))==nt(smith(lap(n+2,e2,s+[1,-1])))
    assert nt(smith(lap(n,ed,s)))==nt(smith(lap(n,ed+[(a,b)]*2,s+[1,-1]))); cnt+=1
print("(a),(e) moves checked on",cnt,"weighted graphs")
def hmap(v,i,x):   # h_i on {frozenset-as-bitmask: coeff}, strands i,i+1 (0-based), from paper F's table
    t=x-1; o={}
    for S,c in v.items():
        p,q=S>>i&1,S>>(i+1)&1
        if p+q!=1: continue
        c=c*(t if p else 1)%P; B=S&~(3<<i)
        for T in (B|1<<i,B|1<<(i+1)): o[T]=(o.get(T,0)+c)%P
    return o
# (b) on the span of e_i, e_{i+1}
for _ in range(100):
    x,g=R.randrange(2,P),R.randrange(1,P); t=x-1
    b=[[1+g*t,g],[g*t,1+g]]; d=(b[0][0]*b[1][1]-b[0][1]*b[1][0])%P
    assert d==(1+g*x)%P and d*(1-x*g*inv(d))%P==1
    for q in (0,1):
        h=hmap({1<<q:1},0,x); assert [((q==k)+g*h.get(1<<k,0))%P for k in (0,1)]==[b[0][q]%P,b[1][q]%P]
print("(b) operator identity ok")
# (c),(d)
c1=c2=0; nontriv=0
while c1<300:
    n=R.randint(2,5); word=[R.randint(1,n-1) for _ in range(R.randint(n-1,9))]
    if set(word)!=set(range(1,n)): continue
    par=R.randrange(2)  # shaded gaps have this parity
    # regions of gap i: one per crossing of sigma_i, region k lies just above the k-th crossing
    num={}; top={}
    for i in range(n+1):
        for k in range(max(1,word.count(i))):
            if i%2==par: num[i,k]=len(num)
    seen=[0]*(n+1); ed=[]
    cur=lambda i:(i,(seen[i]-1)%max(1,word.count(i)))
    for i in word:
        if i%2==par: a=cur(i); seen[i]+=1; ed.append((num[a],num[cur(i)]))
        else: ed.append((num[cur(i-1)],num[cur(i+1)])); seen[i]+=1
    V=len(num); assert cc(V,ed)==1; r=V-1; S=sum(i%2==par for i in word)
    x=R.randrange(2,P); s=None
    t=(x-1)%P; w=[R.randrange(1,P) for _ in word]
    g=[inv(t*z%P) if i%2==par else z for i,z in zip(word,w)]
    tr=0
    for A in range(0,1<<n,2):
        v={A:1}
        for i,z in zip(word,g):
            h=hmap(v,i-1,x)
            for T,c in h.items(): v[T]=(v.get(T,0)+z*c)%P
        tr+=pow(t,bin(A).count("1"),P)*v.get(A,0)
    for i,z in zip(word,w):
        if i%2==par: tr=tr*z%P
    e=n-1+r-S; assert e%2==0
    rhs=pow(t if e>=0 else inv(t),abs(e)//2,P)*F(V,ed,w,x)%P
    sign=(-1)**(n-1+S-r)
    assert (tr-sign*rhs)%P==0; c1+=1
    # (d)
    sg=[R.choice([1,1,1,-1]) for _ in word]; B=[[int(i==j) for j in range(n)] for i in range(n)]
    for i,z in zip(word,sg):
        gg=-z if i%2==par else z; dd=[gg*(u-v) for u,v in zip(B[i],B[i-1])]
        B[i-1]=[u+v for u,v in zip(B[i-1],dd)]; B[i]=[u+v for u,v in zip(B[i],dd)]
    N=[[int(i==j)-B[i][j] for j in range(1,n)] for i in range(1,n)]
    k1,k2=nt(smith(N)),nt(smith(lap(V,ed,sg))); assert k1==k2,(k1,k2); nontriv+=len(k1)>1
print("(c) trace identity with explicit sign (-1)^(n-1+S-r) on",c1,"closed braids; (d) cokernels equal on the same, more than one factor in",nontriv)
