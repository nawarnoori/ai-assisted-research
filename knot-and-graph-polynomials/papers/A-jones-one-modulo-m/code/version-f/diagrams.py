"""Knot diagrams, the Kauffman bracket and the two gluing rules, in plain Python without other packages.

Written by the second referee of Paper A (an AI agent) without use of the paper's programs, and tidied for this folder.
It is a library: the programs glued_knots.py, connected_sums.py and checks.py of this folder import it.
It supports Table 10, Section 15.2, Theorem C and Theorem A.

A knot diagram is a list of crossings (eps, bl, br, tl, tr): the sign, then the edges at bottom left, bottom right,
top left and top right, with both strands pointing up. A Laurent polynomial is a dictionary {power: coefficient}.
"""
from math import gcd
def to_pd(D):
    # Counterclockwise from the incoming lower strand.
    return [(br,tr,tl,bl) if e>0 else (bl,br,tr,tl) for e,bl,br,tl,tr in D]
def from_pd(P):
    """Orients an unoriented PD code by walking along it. Fails unless it is one closed curve and planar."""
    ends={}
    for i,x in enumerate(P):
        for s,e in enumerate(x): ends.setdefault(e,[]).append((i,s))
    assert all(len(v)==2 for v in ends.values()),'edge'
    def other(d):
        a,b=ends[P[d[0]][d[1]]]
        return b if d==a else a
    n=len(P); under=[None]*n; over=[None]*n; d=(0,2); steps=0; lab={}
    out=d
    while True:
        nxt=other(out); lab[out]=lab[nxt]=steps; steps+=1
        i,s=nxt
        if s%2==0: under[i]=s
        else: over[i]=s
        out=(i,(s+2)%4)
        if out==(0,2): break
        assert steps<=2*n+1
    assert steps==2*n,'not one component'
    D=[]
    for i in range(n):
        a,b,c,dd=[lab[(i,(under[i]+k)%4)] for k in range(4)]
        if (over[i]-under[i])%4==3: D.append((1,dd,a,c,b))
        else: D.append((-1,a,b,dd,c))
    assert faces(D)==n+2,'not planar'
    return D
def faces(D):
    P=to_pd(D); ends={}
    for i,x in enumerate(P):
        for s,e in enumerate(x): ends.setdefault(e,[]).append((i,s))
    seen=set(); f=0
    for i in range(len(P)):
        for s in range(4):
            if (i,s) in seen: continue
            f+=1; d=(i,s)
            while d not in seen:
                seen.add(d); a,b=ends[P[d[0]][d[1]]]; o=b if d==a else a
                d=(o[0],(o[1]+1)%4)
    return f
def relabel(D,pairs):
    p={}
    def find(x):
        while p.get(x,x)!=x: x=p[x]
        return x
    for a,b in pairs:
        a,b=find(a),find(b)
        if a!=b: p[a]=b
    return [(c[0],)+tuple(find(x) for x in c[1:]) for c in D]
def change(D,idx):
    idx=set(idx); return [((-c[0],)+c[1:]) if i in idx else c for i,c in enumerate(D)]
def mirror(D): return [(-c[0],)+c[1:] for c in D]
def writhe(D): return sum(c[0] for c in D)
def order(P):
    """An order of the crossings in which few edges are cut at each step. Tries many starting points; the cost is about 2^cut."""
    ends={}
    for i,x in enumerate(P):
        for e in x: ends.setdefault(e,[]).append(i)
    best=None
    for start in range(0,len(P),max(1,len(P)//60)):
        front=set(); done=set(); near=set(); out=[]; cost=0; x=start
        while True:
            out.append(x); done.add(x); near.discard(x)
            for e in set(P[x]):
                if ends[e][0]==ends[e][1]: continue
                if e in front: front.remove(e)
                else: front.add(e); near.add(ends[e][0] if ends[e][1]==x else ends[e][1])
            cost+=2**len(front)
            if best and cost>=best[0]: break
            if not near: break
            x=max(near,key=lambda i:(sum(e in front for e in P[i]),-abs(i-x)))
        if len(out)==len(P) and (best is None or cost<best[0]): best=(cost,out)
    return best[1]
def bracket(D):
    """Kauffman bracket of a knot diagram with <circle>=1, as {power of A: coefficient}.

    The state sum, with every circle counted, is evaluated at A = 2^B, so each partial sum is one integer, and the
    coefficients are read from the binary digits of the result. For a knot of writhe w all powers of A in the final sum are 3w+2
    modulo 4, so each coefficient has 4B bits. This is enough: the coefficients of V are at most 2^n, because V is a sum of
    one signed monomial for each spanning tree of a graph with n edges, and the sum is V times two monomials.
    """
    P=to_pd(D); n=len(P); C=((n+40)//8+1)*8; B=C//4; K=3*n+8; K+=(-(K+3*writhe(D)+2))%4
    front=set(); states={(): 1<<(B*K)}
    def close(m,a,b,v):
        # m: dict end->partner. Joins the ends a and b of one edge pair; returns loops closed.
        if m[a]==b: del m[a],m[b]; return 1
        x,y=m.pop(a),m.pop(b); m[x]=y; m[y]=x; return 0
    for i in order(P):
        x=P[i]; new={}; opts=[(1,((0,1),(2,3))),(-1,((0,3),(1,2)))]
        cnt={}
        for e in x: cnt[e]=cnt.get(e,0)+1
        for st,v in states.items():
            base={}
            for a,b in st: base[a]=b; base[b]=a
            for pw,prs in opts:
                m=dict(base); w=v<<(B*pw) if pw>=0 else v>>(B*-pw); lo=0
                # new arcs between tagged slots, then join tagged slots with the frontier or each other
                for a,b in prs: m[('s',a)]=('s',b); m[('s',b)]=('s',a)
                done=set()
                for s,e in enumerate(x):
                    if s in done: continue
                    if cnt[e]==2:
                        s2=[k for k in range(len(x)) if x[k]==e and k!=s][0]; done.add(s2)
                        lo+=close(m,('s',s),('s',s2),0)
                    elif e in base or e in front:
                        lo+=close(m,('s',s),('f',e),0)
                    else:
                        q=m.pop(('s',s))
                        if q==('s',s): raise ValueError
                        m[('f',e)]=q; m[q]=('f',e)
                for _ in range(lo): w=-((w<<(2*B))+(w>>(2*B)))
                key=tuple(sorted((a,b) for a,b in m.items() if a<b))
                new[key]=new.get(key,0)+w
        for e in cnt:
            if cnt[e]==1:
                if e in front: front.discard(e)
                else: front.add(e)
        states=new
    assert list(states)==[()] and not front
    v=states[()]; out={}; k=0; neg=v<0; v=abs(v); half=1<<(C-1); carry=0
    nb=v.bit_length()//C+2; raw=v.to_bytes(((nb+1)*C)//8+1,'little')
    for k in range(nb):
        c=int.from_bytes(raw[k*C//8:(k+1)*C//8],'little')+carry
        carry=0
        if c>=half: c-=1<<C; carry=1
        if c: out[4*k-K]=-c if neg else c
    # divide by delta = -A^2-A^-2, since every state was counted with all its circles
    q={}; 
    ks=sorted(out)
    r=dict(out)
    for k in range(ks[0],ks[-1]-3):
        c=r.get(k,0)
        if c: q[k+2]=-c; r[k]=0; r[k+4]=r.get(k+4,0)-c
    assert not any(r.values()),'division'
    return q
def jones(D):
    b=bracket(D); w=writhe(D); o={}
    for k,c in b.items():
        e=k-3*w; assert e%4==0
        o[-e//4]=-c if w%2 else c
    return o
def content(p): 
    g=0
    for c in p.values(): g=gcd(g,c)
    return g
def minus1(p):
    q=dict(p); q[0]=q.get(0,0)-1
    return {k:c for k,c in q.items() if c}
def g(p): return content(minus1(p))
def span(p): return max(p)-min(p) if p else 0
def mul(p,q):
    o={}
    for a,x in p.items():
        for b,y in q.items(): o[a+b]=o.get(a+b,0)+x*y
    return {k:c for k,c in o.items() if c}
def power(p,n):
    r={0:1}
    for _ in range(n): r=mul(r,p)
    return r
def div(p,q):
    r=dict(p); lo=min(q); o={}
    while any(r.values()):
        k=min(x for x in r if r[x]); c,m=divmod(r[k],q[lo]); assert m==0
        assert k-lo<=max(p)-max(q),'inexact'
        o[k-lo]=c
        for a,y in q.items(): r[a+k-lo]=r.get(a+k-lo,0)-c*y
    return o
def flip(p): return {-k:c for k,c in p.items()}
def tag(D,t): return [(c[0],)+tuple((t,x) for x in c[1:]) for c in D]
def norm(D):
    n={}; return [(c[0],)+tuple(n.setdefault(x,len(n)) for x in c[1:]) for c in D]
def glue(D1,i,D2,j):
    """Theorem 13.2: closure of X1 X2 sigma^-eps. Returns diagram and the maps old index -> new index."""
    A,B=tag(D1,1),tag(D2,2); x,y=A[i],B[j]; assert x[0]==y[0],'signs'
    R=[c for k,c in enumerate(A) if k!=i]+[c for k,c in enumerate(B) if k!=j]+[(-x[0],y[1],y[2],x[3],x[4])]
    m1={k:k-(k>i) for k in range(len(A)) if k!=i}; m2={k:len(A)-1+k-(k>j) for k in range(len(B)) if k!=j}
    G=norm(relabel(R,[(x[1],y[3]),(x[2],y[4])]))
    G=check(G); return G,m1,m2
def check(D):
    """Same crossings in the same order, checked to be one planar closed curve with the stated signs."""
    E=from_pd(to_pd(D)); assert [c[0] for c in E]==[c[0] for c in D],'orientation'
    return E
def glue12(D1,i,D2,j,half=0):
    """Theorem 12.1. Gives an unoriented code, which is oriented again."""
    A,B=tag(D1,1),tag(D2,2); x,y=A[i],B[j]
    o1=[x[1],x[2],x[4],x[3]]; o2=[y[1],y[3],y[4],y[2]]; o2=o2[2*half:]+o2[:2*half]
    R=[c for k,c in enumerate(A) if k!=i]+[c for k,c in enumerate(B) if k!=j]
    return from_pd(to_pd(relabel(R,list(zip(o1,o2)))))
def smooth_S(D,i):
    x=D[i]; return [c for k,c in enumerate(D) if k!=i],[(x[1],x[2]),(x[3],x[4])]
def S_diagram(D,i):
    R,j=smooth_S(D,i); return from_pd(to_pd(relabel(R,j)))
def link_R(D,i):
    """Linking number of the two-component link got by smoothing crossing i along the orientation."""
    nxt={}
    for k,c in enumerate(D):
        nxt[c[1]]=(k,c[4]); nxt[c[2]]=(k,c[3])
    comp=set(); e=D[i][3]
    while True:
        comp.add(e); k,o=nxt[e]
        if k==i: break
        e=o
    s=sum(c[0] for k,c in enumerate(D) if k!=i and ((c[1] in comp)!=(c[2] in comp)))
    assert s%2==0; return s//2
def braid(w,n=4):
    cur=list(range(n)); m=n; D=[]
    for s in w:
        i=abs(s)-1; D.append((1 if s>0 else -1,cur[i],cur[i+1],m,m+1)); cur[i],cur[i+1]=m,m+1; m+=2
    return check(norm(relabel(D,[(cur[i],i) for i in range(n)])))
def show(p,v='t'): return ' '.join('%+d%s'%(p[k],'' if k==0 else '%s^%d'%(v,k)) for k in sorted(p))


def alexander_at(D,T):
    """Minor of the Alexander matrix at the integer T, by exact elimination."""
    p={}
    def f(x):
        while p.get(x,x)!=x: x=p[x]
        return x
    for e,bl,br_,tl,tr in D:       # the over strand keeps its arc
        x,y=(bl,tr) if e>0 else (br_,tl)
        x,y=f(x),f(y)
        if x!=y: p[x]=y
    arcs={}; R=[]
    for e,bl,br_,tl,tr in D:
        o,i,u=(bl,br_,tl) if e>0 else (br_,bl,tr)
        o,i,u=[arcs.setdefault(f(x),len(arcs)) for x in (o,i,u)]
        r={}
        for k,c in ((o,1-T),(i,T if e>0 else -1),(u,-1 if e>0 else T)): r[k]=r.get(k,0)+c
        R.append(r)
    n=len(D)-1; A=[[r.get(k,0) for k in range(n)] for r in R[:n]]; prev=1; sg=1
    for k in range(n):
        if A[k][k]==0:
            z=[i for i in range(k+1,n) if A[i][k]]
            if not z: return 0
            A[k],A[z[0]]=A[z[0]],A[k]; sg=-sg
        for i in range(k+1,n):
            for j in range(k+1,n): A[i][j]=(A[i][j]*A[k][k]-A[i][k]*A[k][j])//prev
        prev=A[k][k]
    return sg*prev
def alexander(D):
    T=10**30; v=abs(alexander_at(D,T)); 
    if v==0: return {}
    while v%T==0: v//=T
    o={}; k=0
    while v:
        c=v%T
        if c>T//2: c-=T
        if c: o[k]=c
        v=(v-c)//T; k+=1
    return o

