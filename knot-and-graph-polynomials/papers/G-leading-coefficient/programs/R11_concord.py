"""Item 4. L1 and L2 are both obtained from L by adding split circles (new strands) and joining them by bands
g sigma^{+-1} g^{-1} with random g in the larger braid group. L ribbon-concordant to both; L1, L2 only concordant.
Usage: R11_concord.py seed seconds nullities(e.g. 4,6)"""
from R11_lib import *
import sys,time,collections
rng=random.Random(int(sys.argv[1]));T0=time.time();LIM=float(sys.argv[2]);WANT=set(map(int,sys.argv[3].split(",")))
def conj(n,z,l): g=rand_word(rng,n,l);return g+z+inv(g)
F2=[1,2]*6;S=lambda w,k:[g+(k if g>0 else -k) for g in w]
def base():
    want=rng.choice(sorted(WANT))
    if want<=3:
        n=rng.choice((3,4));w=[]
        for _ in range(rng.randint(1,2)): w+=conj(n,rng.choice(([1,1],[-1,-1],[1]*4,F2,inv(F2),[1,2,3]*4 if n==4 else F2)),rng.randint(0,3))
        return n,w
    if want==6: # 7 strands
        w=[]
        for c in (0,2,4): w+=conj(7,S(F2 if rng.random()<.6 else inv(F2),c),rng.randint(0,1))
        return 7,w
    k=rng.randrange(5)
    if k==0: w=conj(5,F2,rng.randint(0,4))+conj(5,S(F2,2) if rng.random()<.6 else inv(S(F2,2)),rng.randint(0,4));return 5,w
    if k==1: return 5,[1,2,3,4]*10
    if k==2: return 6,[1,2,3,4,5]*6
    if k==3: w=conj(5,F2,rng.randint(0,3))+conj(5,inv(S(F2,1)),rng.randint(0,3))+conj(5,S(F2,2),rng.randint(0,2));return 5,w
    n=6;w=conj(n,[1,2,3]*4,rng.randint(0,2))+conj(n,S(F2,3) if rng.random()<.5 else inv(S(F2,3)),rng.randint(0,2));return n,w
def concordant(n,w,r):
    """returns a link on n+r strands or None"""
    m=n+r
    for _ in range(200):
        bands=[]
        for _ in range(r):
            bands+=conj(m,[rng.choice((1,-1))*rng.randint(1,m-1)],rng.randint(1,7))
        nw=list(w)+bands
        c0,k0=perm_components(n,w);c1,k1=perm_components(m,nw)
        if k0!=k1: continue
        # every component of the new link contains strands of exactly one old component
        ok=all((c0[a]==c0[b])==(c1[a]==c1[b]) for a in range(n) for b in range(n)) and set(c1)==set(c1[:n])
        if ok: return m,nw
    return None
def sq(fr):
    a,b=abs(fr.numerator),abs(fr.denominator);x,y=math.isqrt(a),math.isqrt(b)
    return fr>0 and x*x==a and y*y==b and x%2==1 and y%2==1
C=collections.Counter();Fl=collections.Counter()
while time.time()-T0<LIM:
    n,w=base();l=Link(n,w);nu=l.nu
    if nu not in WANT: continue
    trip=[(n,w)]
    maxn=8
    for _ in range(4):
        r=rng.randint(1,max(1,min(3,maxn-n)))
        if n+r>maxn:continue
        x=concordant(n,w,r)
        if x and len(x[1])<130: trip.append(x)
    if len(trip)<3: continue
    j=(nu+1)//2;D=[]
    try: Vs=jones(trip)
    except RuntimeError: C["overflow"]+=1;continue
    for (m,u),V in zip(trip,Vs):
        k=Link(m,u);s,z=sig_seifert(m,u);L=limit(V,j)
        D.append((k.nu,s,k.tors,L,m,u))
        if L is None or k.nu!=nu: Fl["nullity"]+=1;print("NULLITY",n,w,m,u)
        if s!=D[0][1]: Fl["signature"]+=1;print("SIGNATURE",n,w,m,u)
    vals=[]
    for (a,s,t,L,m,u) in D:
        z=[x for x in ipow(-(s+nu%2),1)];re=L[0]*z[0]-L[1]*z[1];im=L[0]*z[1]+L[1]*z[0];assert im==0;vals.append(re)
    for a,b in itertools.combinations(range(len(D)),2):
        kind="L,L1" if a==0 else "L1,L2";C["pairs",nu,kind]+=1
        if D[a][2]!=D[b][2]:C["Tors differ",nu]+=1
        if not sq(Fr(D[a][2],D[b][2])): Fl["tors not odd square",nu]+=1
        x,y=vals[a],vals[b]
        if (x==0)!=(y==0): Fl["zero",nu]+=1;continue
        if x==0: continue
        C["nonzero",nu,kind]+=1
        if x!=y: C["values differ",nu]+=1
        if not sq(Fr(x,y)):
            Fl["NOT odd square",nu]+=1
            if nu%2==0: print("COUNTEREXAMPLE",D[a],D[b])
            elif Fl["NOT odd square",nu]<=2: print("odd nullity example",nu,x,y,D[a][4:],D[b][4:])
print("counts",dict(sorted(C.items(),key=str)));print("failures (for odd nullity they are expected)",dict(Fl))
