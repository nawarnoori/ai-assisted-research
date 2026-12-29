"""Independent check for a braid-with-clasps word: builds a planar diagram (labels of edges), then
 (a) the exact Kauffman bracket by contracting crossings one by one (pairings of open ends),
 (b) the rank of the Alexander matrix from the Wirtinger presentation, for every orientation of the components."""
import sys, itertools
from collections import defaultdict
P=(1<<61)-1
def diagram(n,w):
    """crossings as [a,b,c,d]: edges counterclockwise starting from an UNDER edge (a,c under; b,d over)."""
    par={}
    cnt=[0]
    def new(): cnt[0]+=1; par[cnt[0]]=cnt[0]; return cnt[0]
    def find(x):
        while par[x]!=x: x=par[x]
        return x
    cur=[new() for _ in range(n)]; top=cur[:]; X=[]
    for l in w:
        c=abs(l)
        if c<100:
            i=c-1; bl,br=cur[i],cur[i+1]; tl,tr=new(),new()
            # positive letter: strand bottom-left -> top-right is over.  ccw order: br, tr, tl, bl
            X.append([br,tr,tl,bl] if l>0 else [bl,br,tr,tl]); cur[i],cur[i+1]=tl,tr
        else:
            i=c%100-1; s=c<200; bl,br=cur[i],cur[i+1]; tl,tr=new(),new()
            # rotated sigma^{+-2}: two crossings side by side; middle edges m_up (lower arc's top), m_dn (upper arc's bottom)
            up,dn=new(),new()
            # left crossing: ends bl (SW), dn (SE), up (NE), tl (NW): lower arc bl-up, upper arc tl-dn
            # right crossing: ends dn (SW), br (SE), tr (NE), up (NW): upper arc dn-tr, lower arc up-br
            if s: X.append([dn,up,tl,bl]); X.append([br,tr,up,dn])
            else: X.append([bl,dn,up,tl]); X.append([dn,br,tr,up])
            cur[i],cur[i+1]=tl,tr
    for a,b in zip(cur,top): par[find(a)]=find(b)
    return [[find(e) for e in x] for x in X]
def padd(p,q):
    r=dict(p)
    for k,v in q.items(): r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v}
def pmul(p,q):
    r=defaultdict(int)
    for a,x in p.items():
        for b,y in q.items(): r[a+b]+=x*y
    return {k:v for k,v in r.items() if v}
DEL={2:-1,-2:-1}
def bracket(X):
    st={frozenset():{0:1}}; openends=set(); todo=X[:]
    while todo:
        x=max(todo,key=lambda c:sum(e in openends for e in c)); todo.remove(x)
        new={}
        for pairing,p in st.items():
            for sm,wt in (((x[0],x[1]),(x[2],x[3])),1),(((x[0],x[3]),(x[1],x[2])),-1):
                m={}
                for a,b in pairing: m[a]=b; m[b]=a
                q={k+wt:v for k,v in p.items()}
                for a,b in sm:
                    if a==b: q=pmul(q,DEL); continue
                    # join path end a and path end b
                    ea=m.pop(a,None); eb=None
                    if ea==b: m.pop(b); q=pmul(q,DEL); continue
                    if ea is not None: m.pop(ea,None)
                    eb=m.pop(b,None)
                    if eb is not None: m.pop(eb,None)
                    # an edge label seen for the first time stays open as itself
                    A=ea if ea is not None else a; B=eb if eb is not None else b
                    m[A]=B; m[B]=A
                key=frozenset((min(a,b),max(a,b)) for a,b in m.items())
                new[key]=padd(new.get(key,{}),q)
        st=new; 
        for e in x: openends^={e}
    (k,p),=st.items(); assert not k
    return p
def order_and_leading(p):
    """V up to unit in t=A^{-4}; order at t=-1 after dividing by delta (bracket of the unknot is delta here)"""
    lo=min(p); d=(max(p)-lo)//4; assert all((k-lo)%4==0 for k in p)
    c=[p.get(lo+4*i,0) for i in range(d+1)]; o=0
    while True:
        r=[];s=0
        for a in reversed(c): s=a-s; r.append(s)
        if r[-1]!=0: return o-1,abs(r[-1]),c     # value at t=-1; one factor (t+1) is the unknot's delta
        c=list(reversed(r[:-1])); o+=1
def alexander(X,t):
    # components: follow edges straight through crossings
    ends=defaultdict(list)
    for ci,x in enumerate(X):
        for k,e in enumerate(x): ends[e].append((ci,k))
    comp={}; dirs={}; m=0
    for e0 in ends:
        if e0 in comp: continue
        e=e0; out=ends[e][1] if len(ends[e])>1 else ends[e][0]
        while e not in comp:
            comp[e]=m; dirs[e]=out                      # the edge e runs INTO crossing out
            ci,k=out; k2=(k+2)%4; e=X[ci][k2]; a,b=ends[e]
            out=b if a==(ci,k2) else a
        m+=1
    # arcs: edges joined along over strands
    arc={}
    par={e:e for e in ends}
    def f(e):
        while par[e]!=e: e=par[e]
        return e
    for x in X: par[f(x[1])]=f(x[3])
    arcs={f(e) for e in ends}; idx={a:i for i,a in enumerate(arcs)}
    res={}
    for flip in itertools.product([1,-1],repeat=m-1):
        flip=(1,)+flip; rows=[]
        for ci,x in enumerate(X):
            over_in=1 if dirs[x[1]]==(ci,1) else 3      # over strand enters at position 1 or 3
            if flip[comp[x[1]]]<0: over_in=4-over_in
            # ccw order: travelling from position 1 to 3, position 0 is on the left?  positions ccw: 0,1,2,3 ;
            # going from 1 to 3 the left side is position 0 (ccw order 1,2,3,0: right side is 2)
            L,Rr=(x[0],x[2]) if over_in==1 else (x[2],x[0])
            r=defaultdict(int)
            for a,v in ((L,1),(x[1],-(1-t)),(Rr,-t)): r[idx[f(a)]]=(r[idx[f(a)]]+v)%P
            rows.append(dict(r))
        piv={}
        for r in rows:
            while True:
                r={k:v for k,v in r.items() if v}
                if not r: break
                k=min(r)
                if k in piv:
                    c=r[k]
                    for kk,v in piv[k].items(): r[kk]=(r.get(kk,0)-c*v)%P
                else: iv=pow(r[k],P-2,P); piv[k]={kk:v*iv%P for kk,v in r.items()}; break
        res[flip]=len(arcs)-len(piv)-1
    return m,res
for line in sys.stdin:
    f=line.split()
    if len(f)<4: continue
    X=diagram(int(f[1]),list(map(int,f[3:])))
    o,lead,_=order_and_leading(bracket(X)); m,res=alexander(X,987654321987)
    nu=set(alexander(X,P-1)[1].values())
    print(f[0],'crossings',len(X),'components',m,'order',o,'|leading|',lead,'nullity',nu,'Alexander nullities over all orientations',sorted(set(res.values())),flush=True)
    if len(sys.argv)>1: print('PD',X)
