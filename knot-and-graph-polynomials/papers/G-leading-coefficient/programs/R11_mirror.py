"""Corollary 4.3. (a) links that are concordant to their mirror images must not be excluded. (b) examples it does exclude although
signature and linking numbers do not. Usage: R11_mirror.py seed seconds"""
from R11_lib import *
import sys,time,collections
rng=random.Random(int(sys.argv[1]));T0=time.time();LIM=float(sys.argv[2])
C=collections.Counter();bad=collections.Counter();best=None
def conj(n,z,l): g=rand_word(rng,n,l);return g+z+inv(g)
def shift(w,k): return [g+(k if g>0 else -k) for g in w]
while time.time()-T0<LIM*.6:
    kind=rng.choice(("w tau(w)","w tau(w)","L#mirror","ribbon of w tau(w)"))
    n=rng.choice((3,4,5,6) if kind!="L#mirror" else (2,3,4))
    if rng.random()<.5 and n>=3:
        w=[]
        for _ in range(rng.randint(1,2)): w+=conj(n,rng.choice(([1,1],[1,2]*6,[1,2]*3,[1,1,2,2],[1]*4)),rng.randint(0,3))
    else: w=rand_word(rng,n,rng.randint(1,9))
    tau=lambda w,n:[(-(n-g) if g>0 else (n+g)) for g in w]
    if kind=="L#mirror": u=w+shift([-g for g in w],n-1);m=2*n-1
    else: u=w+tau(w,n);m=n
    if len(u)>80: continue
    if kind.startswith("ribbon"):
        ok=None
        for _ in range(60):
            v=u+conj(m+1,[rng.choice((1,-1))*rng.randint(1,m)],rng.randint(1,7))
            if perm_components(m+1,v)[1]==perm_components(m,u)[1]: ok=v;break
        if not ok: continue
        # new strand must join an old component and no two old ones may merge
        c0,_=perm_components(m,u);c1,_=perm_components(m+1,ok)
        if not (set(c1)==set(c1[:m]) and all((c0[a]==c0[b])==(c1[a]==c1[b]) for a in range(m) for b in range(m))): continue
        u=ok;m+=1
    l=Link(m,u);nu=l.nu
    if nu not in (2,4,6): continue
    V=jones([(m,u)])[0];L=limit(V,nu//2);C[kind,nu]+=1
    if L!=(0,0):
        C[kind,nu,"nonzero"]+=1
        if nu%4==2: bad[kind]+=1;print("WRONGLY EXCLUDED",kind,m,u,L)
print("links concordant to their mirror image:",dict(sorted(C.items(),key=str)),"wrongly excluded:",dict(bad))
E2=collections.Counter()
while time.time()-T0<LIM:
    n=rng.choice((3,4,5));w=[]
    for _ in range(rng.randint(2,4)):
        a=conj(n,[1,1] if rng.random()<.5 else [-1,-1],rng.randint(0,2));b=conj(n,[1,1] if rng.random()<.5 else [-1,-1],rng.randint(0,2))
        w+=a+b+inv(a)+inv(b)
    if len(w)>60: continue
    l=Link(n,w)
    if l.nu!=2: continue
    s=sig_seifert(n,w)[0];lk=linking(n,w);E2["nu=2"]+=1
    if s or any(map(any,lk)): continue
    E2["nu=2, sigma=0, all lk=0"]+=1
    L=limit(jones([(n,w)])[0],1)
    if L!=(0,0):
        E2["and c_1!=0"]+=1
        key=(len(w),n)
        if best is None or key<best[0]: best=(key,n,w,L,l.tors,len(lk))
print(dict(E2));print("shortest example",best)
if best:
    _,n,w,L,t,c=best;m=[-g for g in w]
    print(" mirror: sigma",sig_seifert(n,m)[0],"limit",limit(jones([(n,m)])[0],1),"; R(ab;ab)",Link(n,w).R()[0,1,0,1],"mirror",Link(n,m).R()[0,1,0,1],"; components",c)
