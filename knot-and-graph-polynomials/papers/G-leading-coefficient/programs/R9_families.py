"""R9, items 1 and 2: signed limits on families that were not tested before.
Modes: cables (m-parallels with framings), boundary (0-framed parallels), pretzel, oddnu (odd nullity 5 and 7).
check() of R3_AB tests: vanishing, |c_j|, the signed even formula, the signed odd formula (n odd)."""
from R3_AB import *
from math import gcd
which=sys.argv[1];rng=random.Random(int(sys.argv[2]));T=float(sys.argv[3]);t0=time.time();st={}
def full(a,m,k):
    """k full twists on the strands a..a+m-1"""
    if m<2:return []
    r=list(range(a,a+m-1))*m
    return r*k if k>=0 else inv(r)*(-k)
def cable(n,w,m):
    """blackboard m-parallel of the closed braid (n,w)"""
    o=[]
    for g in w:
        i=abs(g);a=(i-1)*m
        # m strands cross m strands: positive crossings sigma_{a+m-k+l}
        r=[a+m-k+l for k in range(m) for l in range(m)]
        o+=r if g>0 else inv(r)
    return n*m,o
def comps(n,w):
    p=list(range(n))
    for x in w:i=abs(x)-1;p[i],p[i+1]=p[i+1],p[i]
    seen=set();c=0
    for i in range(n):
        if i not in seen:
            c+=1
            while i not in seen:seen.add(i);i=p[i]
    return c
KN={"trefoil":(2,[1,1,1]),"mirror trefoil":(2,[-1]*3),"T25":(2,[1]*5),"fig8":(3,[1,-2,1,-2]),"6_2":(3,[1,1,1,-2,1,-2]),"6_3":(3,[1,1,-2,1,-2,-2]),"unknot2":(2,[1]),"unknot3":(3,[1,-2]),"T34":(3,[1,2]*4)}
def odd(n,w):return (n,w) if n%2 else (n+1,w+[n])
def report():
    print("nu: links, c!=0, T-term!=0, odd n (sign tested), signed-B failures, failures")
    for k in sorted(st):print(k,st[k])
if which=="cables":
    N=0
    while time.time()-t0<T:
        nm=rng.choice(list(KN));n,w=KN[nm];m=rng.choice([2,3,4])
        if n*m>8:continue
        e=sum(1 if g>0 else -1 for g in w)
        N0,W=cable(n,w,m);k=rng.choice([0,0,2,-2,1,-1,4]);W=W+full(1,m,k-e)
        # a random braid of small length between the parallels, or a further cable twist block
        if rng.random()<.6:W=W+rnd(m,rng.randrange(0,5),rng) if m>1 else W
        if rng.random()<.3:
            i=rng.randrange(1,N0-1);g=rnd(N0,2,rng);W=W+g+full(i,3,2)+inv(g)
        N0,W=odd(N0,W)
        if len(W)>130 or Braid(N0,W).nu==0:continue
        check(N0,W,st);N+=1
    report()
if which=="boundary":
    for nm,(n,w) in KN.items():
        for m in (2,3,4):
            if n*m>9 or time.time()-t0>T:continue
            e=sum(1 if g>0 else -1 for g in w)
            N0,W=cable(n,w,m);W=W+full(1,m,-e);assert comps(N0,W)==m
            N0,W=odd(N0,W);B=Braid(N0,W);nu=B.nu
            Q0=all(B.Q(B.kap[i],B.kap[j],B.y[k],B.y[l])==0 for i,j in combinations(range(nu),2) for k,l in combinations(range(nu),2))
            c=coeffs(N0,W,m);o=next(i for i,x in enumerate(c) if x)
            check(N0,W,st)
            print(nm,"parallels",m,"nu",nu,"|Tors|",B.tors,"Q=0 on K",Q0,"order",o,"first coeff",c[o],flush=True)
            assert nu==m-1 and Q0 and o==m-1
    report()
if which=="pretzel":
    # Kauffman bracket of the pretzel link from its columns; compared with the closed braid of the cyclic chain
    from collections import defaultdict
    def pm(p,q):
        r=defaultdict(int)
        for a,x in p.items():
            for b_,y in q.items():r[a+b_]+=x*y
        return {k:v for k,v in r.items() if v}
    def pa(p,q):
        r=defaultdict(int,p)
        for k,v in q.items():r[k]+=v
        return {k:v for k,v in r.items() if v}
    dl={2:-1,-2:-1}
    def col(a):
        """column of a crossings (two vertical strands twisted): x*(vertical pair)+y*(cup-cap)"""
        x,y={0:1},{}
        s=1 if a>0 else -1
        for _ in range(abs(a)):
            # multiply by A^s*1+A^-s*e in TL_2
            x,y=pm(x,{s:1}),pa(pa(pm(y,{s:1}),pm(x,{-s:1})),pm(pm(y,dl),{-s:1}))
        return x,y
    def bracket(a):
        # state: j cup-cap columns out of r: loops: j=0 -> r loops, else r=all.. ; k vertical columns -> max(k,..)
        r=len(a);poly=[{0:1}]          # poly[k]: coefficient sum with k vertical columns
        for q in a:
            x,y=col(q);new=[{} for _ in range(len(poly)+1)]
            for k,p in enumerate(poly):
                new[k+1]=pa(new[k+1],pm(p,x));new[k]=pa(new[k],pm(p,y))
            poly=new
        tot={}
        for k,p in enumerate(poly):
            loops=k if k>0 else 2      # k vertical columns cut the plane picture into k loops; none: top and bottom circle
            q=p
            for _ in range(loops-1):q=pm(q,dl)
            tot=pa(tot,q)
        return tot
    def norm(p):
        lo=min(p);v=[p.get(lo+2*i,0) for i in range((max(p)-lo)//2+1)]
        while v and v[-1]==0:v.pop()
        return tuple(v) if v[0]>0 else tuple(-x for x in v)
    def chain(a):
        # the order of the columns along the braid was found with R9_chain.py (|det| of the pretzel link)
        r=len(a);w=[];h=list(range(r-1,1,-1))
        for i in {4:(0,1,3,2),6:(0,1,2,5,4,3)}[r]:
            s=1 if a[i]>0 else -1
            w+=[(i+1)*s]*abs(a[i]) if i<r-1 else h+[s]*abs(a[i])+inv(h)
        return r,w
    tests=0;bad=0;same=0;seen=set();n6=0
    vals=[2*x for x in range(-6,7) if x]
    def lcm(l):
        r=1
        for x in l:r=r*abs(x)//gcd(r,abs(x))
        return r
    while time.time()-t0<T:
        r=rng.choice([4,4,4,6]);a=[rng.choice(vals) for _ in range(r)]  # even number of columns: only then all columns can be oriented in parallel
        if r>=4 and rng.random()<.3:a[1]=-a[0];a[3]=-a[2]
        if tuple(a) in seen or sum(abs(x) for x in a)>40:continue
        S0=sum(Fr(1,x) for x in a)
        if S0!=0 and rng.random()<.97:continue
        seen.add(tuple(a))
        n,w=chain(a)
        V=jones(n,w);b1=norm({-2*k:v for k,v in V.items()});b2=norm(bracket(a));b3=norm({-k:v for k,v in bracket(a).items()})
        same+=b1 in(b2,b3);tests+=1
        n,w=odd(n,w)
        if S0==0:
            B=Braid(n,w);assert B.nu==1,(a,n,w,B.nu)
            check(n,w,st)
            # Delta from the Seifert fibration, H Section 10.1
            L=lcm(a);pr=Fr(1)
            for x in a:pr*=abs(x)
            tors=pr/L**2;assert tors==B.tors
            # log-derivatives: Delta=tors*prod of (T^m-1)/(m(T-1)) powers; second derivative at 1 for symmetric Delta: sum of (m^2-1)/12
            d2=tors*(Fr(r-2)*(L*L-1)-sum((L//abs(x))**2-1 for x in a))/12
            c1=coeffs(n,w,1)[1];u=sum(1 if g>0 else -1 for g in w)-n+1;sg,_=signature(seifert_sym(n,w))
            e=(sg+1+u)%4;v=tors-6*d2;bad+=not(e%2==0 and c1==(v if e==0 else -v));n6+=1
    print("pretzel links with even columns",tests,"same bracket as the closed braid",same,"; nullity 1:",n6,"failures of i^(sigma+1)(|Tors|-6Delta''(1))",bad)
    report()
if which=="oddnu":
    while time.time()-t0<T:
        n=rng.choice([7,7,9]);w=[]
        for _ in range(rng.randrange(1,4)):
            g=rnd(n,rng.randrange(0,5),rng);h=rng.choice([3,3,5]);i=rng.randrange(1,n-h+2);w+=g+full(i,h,rng.choice([2,-2]))+inv(g)
        for _ in range(rng.choice([1,1,1,3])):
            g=rnd(n,rng.randrange(0,4),rng);w+=g+[rng.choice([-1,1])*rng.randrange(1,n)]*rng.randrange(1,4)+inv(g)
        if len(w)>120:continue
        nu=Braid(n,w).nu
        if nu not in(5,7):continue
        check(n,w,st)
    report()
print("seconds",round(time.time()-t0))
