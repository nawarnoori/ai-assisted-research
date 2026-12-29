# Referee's own library (written from scratch; shares no code with the paper's programs).
# A diagram is a list of events, read from bottom to top:
#  ('u',i): new cup at places i,i+1 ; ('n',i): cap joining places i,i+1 ; ('x',i,e): crossing A^e*1 + A^-e*(turn-back)
from functools import lru_cache
K=160; HALF=1<<(K-1); MASK=(1<<K)-1
def dec(n):
    out=[];
    while n:
        d=n&MASK
        if d>=HALF: d-=1<<K
        out.append(d); n=(n-d)>>K
    return out
def bracket(ev):
    """returns (offset, coefficient list) in B=A^2 with an extra A-power aoff: <D>=A^aoff * sum c_k B^(k+off)"""
    st={():1}; off=0; aoff=0; LOOP=-(1+(1<<(2*K)))
    def turn(m,i):
        # apply cap-cup at i,i+1: returns (newmatching, loop?)
        if m[i]==i+1: return m,True
        a,b=m[i],m[i+1]; l=list(m); l[a]=b; l[b]=a; l[i]=i+1; l[i+1]=i; return tuple(l),False
    for e in ev:
        new={}
        i=e[1]
        if e[0]=='u':
            for m,c in st.items():
                f=lambda p:p if p<i else p+2
                l=[f(p) for p in m]; l[i:i]=[i+1,i]; new[tuple(l)]=c
            st=new; continue
        if e[0]=='n':
            for m,c in st.items():
                m2,lp=turn(m,i); l=list(m2); del l[i:i+2]
                l=tuple(p if p<i else p-2 for p in l)
                c=c*LOOP if lp else c<<K
                new[l]=new.get(l,0)+c
            off-=1
        else:
            s=e[2]
            for m,c in st.items():
                # A^s*1+A^-s*e ; scaled by A: B or 1
                one=(c<<K) if s>0 else c; two=c if s>0 else (c<<K)
                new[m]=new.get(m,0)+(one<<K)
                m2,lp=turn(m,i)
                new[m2]=new.get(m2,0)+(two*LOOP if lp else two<<K)
            off-=1; aoff-=1
        st={m:c for m,c in new.items() if c}
    if not st: return 0,0,[]
    assert list(st)==[()]
    return aoff,off,dec(st[()])
class Dia:
    def __init__(s,ev):
        s.ev=ev; par=[];sg=[]
        def find(e):
            d=1
            while par[e]!=e: d*=sg[e]; e=par[e]
            return e,d
        pos=[]; X=[]; s.hist=[]
        for e in ev:
            i=e[1]; s.hist.append(list(pos))
            if e[0]=='u':
                k=len(par); par.append(k); sg.append(1); pos[i:i]=[(k,1),(k,-1)]
            elif e[0]=='n':
                (a,da),(b,db)=pos[i],pos[i+1]; ra,xa=find(a); rb,xb=find(b)
                if ra!=rb: par[rb]=ra; sg[rb]=-(da*db)*xa*xb
                del pos[i:i+2]
            else:
                X.append((pos[i],pos[i+1],e[2])); pos[i],pos[i+1]=pos[i+1],pos[i]
        assert not pos
        roots=[]
        for k in range(len(par)):
            r=find(k)[0]
            if r not in roots: roots.append(r)
        s.mu=len(roots); s.comp=[roots.index(find(k)[0]) for k in range(len(par))]; s.dir=[find(k)[1] for k in range(len(par))]
        s.w=[0]*s.mu; s.lk={(a,b):0 for a in range(s.mu) for b in range(a+1,s.mu)}
        for (a,da),(b,db),g in X:
            q=g*da*db*s.dir[a]*s.dir[b]; ca,cb=s.comp[a],s.comp[b]
            if ca==cb: s.w[ca]+=q
            else: s.lk[min(ca,cb),max(ca,cb)]+=q
        for k in s.lk: assert s.lk[k]%2==0; s.lk[k]//=2
        s.writhe=sum(s.w)+2*sum(s.lk.values())
    def sub(s,T):
        T=set(T); out=[]
        for e,pos in zip(s.ev,s.hist):
            i=e[1]; n=sum(1 for p in pos[:i] if s.comp[p[0]] in T)
            if e[0]=='u':
                continue_=None
            out.append((e,pos,n))
        res=[]; k=0
        for e,pos,n in out:
            i=e[1]
            if e[0]=='u':
                if s.comp[k] in T: res.append(('u',n))
                k+=1
            elif e[0]=='n':
                if s.comp[pos[i][0]] in T: res.append(('n',n))
            else:
                a=s.comp[pos[i][0]] in T; b=s.comp[pos[i+1][0]] in T
                if a and b: res.append(('x',n,e[2]))
        return res
    def V(s):
        """V as (dict exponent of s=t^(1/2) -> coeff)"""
        a,o,c=bracket(s.ev)
        # <D>=delta*(-A^3)^w V ; delta=-(B+1/B)
        c=c[:]; q=[]
        # divide sum c_k B^k by -(1+B^2)
        q=[0]*max(0,len(c)-2); r=c[:]
        for k in range(len(q)): q[k]=-r[k]; r[k]+=q[k]; r[k+2]+=q[k]
        assert not any(r)
        w=s.writhe; sg=-1 if w%2 else 1
        ex=a-3*w; assert ex%2==0
        return {-(ex//2+o+1+k):sg*v for k,v in enumerate(q) if v}
def divW(V,mu):
    """V/(-s-1/s)^(mu-1) as dict in exponent of t, or None"""
    for _ in range(mu-1):
        if not V: return {}
        lo=min(V);hi=max(V); r=dict(V); q={}
        for k in range(lo,hi-1):
            x=r.get(k,0)
            if x: q[k+1]=-x; r[k]=0; r[k+2]=r.get(k+2,0)-x
        if any(r.values()): return None
        V=q
    assert all(k%2==0 for k in V); return {k//2:v for k,v in V.items()}
def W_all(D):
    from itertools import combinations
    res={():{0:1}}
    for r in range(1,D.mu+1):
        for T in combinations(range(D.mu),r):
            d=Dia(D.sub(T)) if r<D.mu else D
            assert d.mu==r
            res[T]=divW(d.V(),r)
    return res
def ev1(p,t=-1): return sum(v*(1 if k%2==0 else -1) for k,v in p.items()) if t==-1 else sum(p.values())
def pmul(a,b):
    r={}
    for i,x in a.items():
        for j,y in b.items(): r[i+j]=r.get(i+j,0)+x*y
    return {k:v for k,v in r.items() if v}
def padd(a,b,c=1):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
def pdiv(p,m):
    """divide Laurent p by monic list polynomial m (low to high); quotient or None"""
    if not p: return {}
    lo=min(p); n=max(p)-lo; r=[p.get(lo+k,0) for k in range(n+1)]; d=len(m)-1; q={}
    for k in range(n-d,-1,-1):
        c=r[k+d]
        if c:
            q[lo+k]=c
            for j in range(d+1): r[k+j]-=c*m[j]
    return None if any(r) else q
def order_at_1(p):
    k=0
    while p:
        q=pdiv(p,[-1,1])
        if q is None: return k
        p=q;k+=1
    return 99
def braid_closure(w,n):
    ev=[('u',i) for i in range(n)]
    ev+=[('x',abs(a)-1,1 if a>0 else -1) for a in w]
    return ev+[('n',i) for i in range(n-1,-1,-1)]
def cable(D,mult,framing=None):
    """replace component c by mult[c] parallels with framing (default 0) ; the twists go in after the first cup"""
    framing=framing or [0]*D.mu; ev=[]; k=0; done=set()
    m=lambda p:mult[D.comp[p[0]]]
    for e,pos in zip(D.ev,D.hist):
        i=e[1]; n=sum(m(p) for p in pos[:i])
        if e[0]=='u':
            c=D.comp[k]; q=mult[c]; ev+=[('u',n+j) for j in range(q)]; k+=1
            if c not in done:
                done.add(c); f=framing[c]-D.w[c]
                ev+=[('T',n,q,f,c)]
        elif e[0]=='n':
            q=m(pos[i]); ev+=[('n',n+j) for j in range(q-1,-1,-1)]
        else:
            a,b=m(pos[i]),m(pos[i+1])
            for r in range(a-1,-1,-1):
                for c in range(b): ev.append(('x',n+r+c,e[2]))
    return ev
def expand(ev,pattern=lambda n,q,c:[]):
    out=[]
    for e in ev:
        if e[0]=='T':
            _,n,q,f,c=e
            for _ in range(abs(f)*q):
                out+=[('x',n+j,1 if f>0 else -1) for j in range(q-1)]
            out+=pattern(n,q,c)
        else: out.append(e)
    return out
def clasp(n,e): return [('u',n+2),('x',n+1,e),('x',n,-e),('n',n+1)]
def bing(D,which,e=(1,1)):
    ev=cable(D,[2 if c in which else 1 for c in range(D.mu)])
    return expand(ev,lambda n,q,c: clasp(n,e[0])+clasp(n,e[1]) if q==2 else [])
def whitehead(D,which,e=1,fr=0):
    ev=cable(D,[2 if c in which else 1 for c in range(D.mu)],[fr if c in which else D.w[c] for c in range(D.mu)])
    return expand(ev,lambda n,q,c: clasp(n,e) if q==2 else [])
def conway_braid(w,n):
    """Conway polynomial (up to sign) of the closure from a minor of 1-Burau, as list a_k"""
    KK=128; X=1<<KK
    # matrices with entries times t^neg ; use integer Laurent through a common power of t
    M=[[int(i==j) for j in range(n)] for i in range(n)]; neg=0
    for a in w:
        i=abs(a)-1
        for r in range(n):
            x,y=M[r][i],M[r][i+1]
            if a>0: M[r][i],M[r][i+1]=x-x*X+y, x*X      # [[1-t,t],[1,0]]
            else:                                       # inverse times t: [[0,t],[1,t-1]]
                for j in range(n):
                    if j not in(i,i+1): M[r][j]*=X
                M[r][i],M[r][i+1]=y, x*X+y*X-y
        if a<0: neg+=1
    T=X**neg; N=[[ (T if i==j else 0)-M[i][j] for j in range(1,n)] for i in range(1,n)]
    def det(A):
        if len(A)==0: return 1
        if len(A)==1: return A[0][0]
        return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(len(A)) if A[0][j])
    d=det(N); c=[]
    H=X>>1
    while d:
        z=d&(X-1)
        if z>=H: z-=X
        c.append(z); d=(d-z)>>KK
    while c and c[0]==0: c.pop(0)
    if not c: return [0]
    m=len(c)-1; assert c==[(-1)**m*x for x in c[::-1]]
    from math import comb
    p={-m+2*k:x for k,x in enumerate(c)}; a=[0]*(m+1)
    for k in range(m,-1,-1):
        x=p.get(k,0); a[k]=x
        if x:
            for j in range(k+1):
                p[k-2*j]=p.get(k-2*j,0)-x*(-1)**j*comb(k,j)
    assert not any(p.values()); return a
