# Paper A uses this for the tests of the criteria for periodic knots on powers of braids (made by a referee). How to run it: see README.md of the paper folder.
"""Independent check of Result 15 (referee E).  python3 E_periodic.py

A word on n strands uses s_i, s_i^-1 (crossings) and e_i (cup and cap). Its closure in the
annulus is a diagram D; the closure of its p-th power in the plane is the p-fold symmetric
diagram. All polynomials are arrays modulo p in the Temperley-Lieb algebra.
 test 1: Lemma B1 for random words, e_i included.
 test 2: every braid word up to a given length on 2..p-1 strands whose p-th power closes to
         a knot: is V = 1 modulo p ? how many pass Przytycki's Theorem 3.4 with V = 1 ?
 test 3: words with e_i that close to a knot (quotients that are not closed braids):
         V = 1 modulo p must happen exactly when P_D = (-A^3)^w z modulo p (Theorem B4).
"""
import itertools, random, sys
import numpy as np
random.seed(5)

class TL:
    def __init__(s,n,p,half):
        s.n,s.p,s.h=n,p,half
        ident=tuple([i+n for i in range(n)]+[i for i in range(n)])   # points 0..n-1 bottom, n..2n-1 top
        s.idx={ident:0}; s.b=[ident]; s.t={}
        q=0
        while q<len(s.b):
            for i in range(n-1):
                d=list(s.b[q]); a,b=n+i,n+i+1; loop=0
                if d[a]==b: loop=1
                else:
                    x,y=d[a],d[b]; d[x]=y; d[y]=x; d[a]=b; d[b]=a
                d=tuple(d)
                if d not in s.idx: s.idx[d]=len(s.b); s.b.append(d)
                s.t[q,i]=(s.idx[d],loop)
            q+=1
        s.close=[s.loops(d) for d in s.b]
    def loops(s,d):                       # (contractible, essential) loops of the closure
        n=s.n; seen=set(); c=e=0
        for st in range(n):
            if st in seen: continue
            x=st; wind=0
            while True:                   # at a point of the lower edge, walk through the diagram
                seen.add(x%n); y=d[x]
                seen.add(y%n)
                # leaving through the top edge: continue at the bottom, winding +1
                if y>=n: wind+=1; x=y-n
                else: wind-=1; x=y+n
                if x==st: break
                if x%n==st and x!=st: pass
            if wind: e+=1
            else: c+=1
        return c,e
    def one(s):
        m=np.zeros((len(s.b),2*s.h+1),dtype=np.int64); m[0,s.h]=1; return m
    def sh(s,v,k): return np.roll(v,k,axis=-1)
    def dl(s,v): return -(s.sh(v,2)+s.sh(v,-2))
    def mulE(s,m,i):
        o=np.zeros_like(m); ds=s.dl(m)
        for q in range(len(s.b)):
            k,l=s.t[q,i]; o[k]+=ds[q] if l else m[q]
        return o%s.p
    def word(s,m,w):
        for kind,i in w:
            e=s.mulE(m,i); m=e if kind==0 else (s.sh(m,kind)+s.sh(e,-kind))%s.p
        assert not m[:,:4].any() and not m[:,-4:].any(), 'range too small'
        return m
    def annular(s,m):
        out=np.zeros((s.n+1,2*s.h+1),dtype=np.int64)
        for q in range(len(s.b)):
            c,e=s.close[q]; v=m[q]
            for _ in range(c): v=s.dl(v)
            out[e]=(out[e]+v)%s.p
        return out
    def plane(s,ann):
        tot=np.zeros(2*s.h+1,dtype=np.int64)
        for k in range(s.n+1):
            v=ann[k]
            for _ in range(k): v=s.dl(v)
            tot=(tot+v)%s.p
        return tot

def trace(w,n,times):
    """components, writhe and winding number of the first component of the closure of w^times"""
    W=list(w)*times; L=len(W); seen=set(); comps=0; dirs={}; first=None
    for start in itertools.product(range(L),range(n)):
        if start in seen: continue
        comps+=1; (lev,x),up,wind=start,True,0
        while True:                       # (lev,x) is the point just below letter number lev
            seen.add((lev,x))
            l=lev if up else (lev-1)%L    # the letter entered next
            if not up and lev==0: wind-=1
            kind,i=W[l]
            if x in(i,i+1):
                x=2*i+1-x
                if kind==0: up=not up
                else: dirs.setdefault(l,[]).append(1 if up else -1)
            if up:
                lev=(l+1)%L
                if l==L-1: wind+=1
            else: lev=l
            if (lev,x)==start and up: break
        if first is None: first=wind
    return comps,sum(W[l][0]*d[0]*d[1] for l,d in dirs.items()),first

def lift(ann,s):
    """sum c_k(A^p) delta^k"""
    p=s.p; h=s.h; out=np.zeros_like(ann)
    for k in range(s.n+1):
        nz=np.nonzero(ann[k])[0]
        for j in nz:
            e=(j-h)*p
            assert abs(e)<h-2*s.n-4
            out[k,h+e]=ann[k,j]
    return s.plane(out)
def target(s,wr):
    v=np.zeros(2*s.h+1,dtype=np.int64); v[s.h+3*wr]=(-1)**wr; return s.dl(v)%s.p

ONLY3='only3' in sys.argv
print('test 1: Lemma B1, random words with crossings and cup-cap pairs')
for p in(() if ONLY3 else (3,5,7)):
    n_ok=0
    for _ in range(60):
        n=random.randint(1 if False else 2,5 if p<7 else 4); l=random.randint(1,6)
        w=[(random.choice([1,-1,1,-1,0]),random.randrange(n-1)) for _ in range(l)]
        s=TL(n,p,p*(3*l+2*n+4)+12)
        a=s.annular(s.word(s.one(),w)); b=s.plane(s.annular(s.word(s.one(),w*p)))
        assert (b==lift(a,s)).all(),(p,n,w); n_ok+=1
    print(' p =',p,':',n_ok,'words agree')

def shape(comps_wr,s,vec):
    """V modulo (p, t^p - 1) equal to 1 ?  vec = plane bracket, divided by delta(-A^3)^w = test vec = target mod (A^{4p}-1)"""
    wr=comps_wr
    d=(vec-target(s,wr))%s.p
    # V = 1 + (t^p-1)U  <=>  d is a multiple of delta*(A^{4p}-1): divide by delta exactly, then fold
    v=d.copy(); h=len(v); q=np.zeros_like(v)
    for j in range(h-1,3,-1):           # divide by -(A^2+A^-2): leading term -A^2
        c=v[j]
        if c: q[j-2]=(-c)%s.p; v[j]=0; v[j-4]=(v[j-4]-c)%s.p
    assert not v.any()
    fold=np.zeros(4*s.p,dtype=np.int64)
    for j in np.nonzero(q)[0]: fold[(j-s.h)%(4*s.p)]+=q[j]
    return not (fold%s.p).any()

print('test 2: closures of p-th powers of braids on 2..p-1 strands')
for p,lens in() if ONLY3 else ((3,{2:9}),(5,{2:9,3:8,4:7}),(7,{2:9,3:8,4:7,5:6,6:5})):
    for n,L in lens.items():
        s=TL(n,p,p*(3*L+2*n+4)+12); knots=triv=pas=0
        def rec(w,m):
            global knots,triv,pas
            if len(w)>=n-1:
                perm=list(range(n))
                for k,i in w: perm[i],perm[i+1]=perm[i+1],perm[i]
                x=0;c=0
                while True:
                    x=perm[x];c+=1
                    if x==0:break
                if c==n:
                    knots+=1; b=lift(s.annular(m),s); wr=p*sum(k for k,_ in w)
                    if (b==target(s,wr)).all(): triv+=1; print('  V = 1 modulo',p,':',w)
                    if shape(wr,s,b): pas+=1
            if len(w)==L: return
            for i in range(n-1):
                for k in(1,-1):
                    if w and w[-1]==(-k,i): continue
                    if w and w[-1][1]>i+1: continue     # far commutation: one order is enough
                    rec(w+[(k,i)],s.word(m,[(k,i)]))
        rec([],s.one())
        print(f' p = {p}, {n} strands, words up to {L} letters: {knots} knots, V = 1 modulo p: {triv}, allowed by V = 1 modulo (p, t^p - 1): {pas}',flush=True)

print('test 3: quotients that are not closed braids (words containing cup-cap pairs)')
for p,n in((5,2),(5,3),(5,4),(7,3),(7,4),(7,5)):
    cnt={}; ex=None
    for _ in range(2500):
        l=random.randint(2,9)
        w=[(random.choice([1,-1,1,-1,0]),random.randrange(n-1)) for _ in range(l)]
        c,wr,lam=trace(w,n,1)
        if c!=1: continue
        cp,wrp,_=trace(w,n,p)
        if cp!=1: assert lam%p==0; continue
        s=TL(n,p,p*(3*l+2*n+4)+12)
        a=s.annular(s.word(s.one(),w)); b=lift(a,s); assert wrp==p*wr
        one=(b==target(s,wrp)).all()
        t=np.zeros_like(a); t[1,s.h+3*wr]=(-1)**wr%p
        core=(a==t).all()
        assert one==core; assert not one or abs(lam)==1
        # Lemma B3 at A = -1
        val=[int(sum(int(a[k,j])*(1 if (j-s.h)%2==0 else -1) for j in np.nonzero(a[k])[0]))%p for k in range(n+1)]
        deg=max(k for k in range(n+1) if val[k]); assert deg==abs(lam) and val[deg] in(1,p-1)
        key=(abs(lam),bool(one)); cnt[key]=cnt.get(key,0)+1
    print(' p =',p,'strands',n,': (winding number, V = 1 modulo p): count',dict(sorted(cnt.items())),flush=True)
