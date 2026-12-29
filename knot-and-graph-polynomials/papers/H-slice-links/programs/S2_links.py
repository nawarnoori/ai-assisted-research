"""Referee's library: links as lists of events of a height function (cups, caps, crossings), cabling, clasps, bands,
Wirtinger group, Milnor invariants (Magnus expansion of the longitudes), multivariable Alexander nullity."""
import random, itertools
P=(1<<61)-1
class Link:
    def __init__(s,ev):
        s.ev=ev; cur=[]; nxt={}; ns=0; s.cr=[]   # segments have ends 0 (lower/start) and 1
        def join(a,b): nxt[a]=b; nxt[b]=a
        s.levels=[]                               # segment ends at the top before each event
        for t,i in ev:
            s.levels.append(list(cur))
            if t=='u': cur[i:i]=[(ns,0),(ns,1)]; ns+=1
            elif t=='n': join(cur[i],cur[i+1]); del cur[i:i+2]
            else:
                a,b=cur[i],cur[i+1]; join(a,(ns,0)); join(b,(ns+1,0))      # a goes to position i+1, b to i
                s.cr.append((t,a,b,(ns,0),(ns+1,0))); cur[i]=(ns+1,1); cur[i+1]=(ns,1); ns+=2
        assert not cur
        s.levels.append([]); s.nxt=nxt
        # walk along the components: seg -> (component, direction, index)
        s.comp={}; s.dir={}; s.walk=[]
        for g in range(ns):
            if g in s.comp: continue
            c=len(s.walk); w=[]; h=(g,0)
            while h[0] not in s.comp:
                s.comp[h[0]]=c; s.dir[h[0]]=h[1]; w.append(h[0]); h=nxt[(h[0],1-h[1])]
            assert h==(g,0); s.walk.append(w)
        s.mu=len(s.walk)
        # passages: for each junction (out of seg x) at a crossing
        at={}; s.sign=[]
        for k,(t,a,b,a2,b2) in enumerate(s.cr):
            # direction of the strand a -> a2 : up if a2 is entered at end 0
            ua=1 if s.dir[a2[0]]==0 else -1; ub=1 if s.dir[b2[0]]==0 else -1
            s.sign.append((1 if t=='+' else -1)*ua*ub)
            over_a=(t=='+')
            for (x,x2,up,ov) in ((a,a2,ua,over_a),(b,b2,ub,not over_a)):
                inn=x[0] if up==1 else x2[0]
                at[(inn, x if up==1 else x2)]=(k,ov)
        # arcs
        s.arc={}; s.arccomp=[]; s.pas=[]
        for c,w in enumerate(s.walk):
            # start each component just after an underpass if there is one
            L=[]
            for g in w:
                e=(g,1-s.dir[g]); L.append(at.get((g,e)))
            st=[i for i,x in enumerate(L) if x and not x[1]]
            if st: r=st[0]+1; w=w[r:]+w[:r]; L=L[r:]+L[:r]
            first=len(s.arccomp); s.arccomp.append(c); un=[]
            for j,g in enumerate(w):
                s.arc[g]=len(s.arccomp)-1
                if L[j] and not L[j][1]:
                    un.append(L[j][0])
                    if j<len(w)-1: s.arccomp.append(c)
            s.pas.append((first,un))
        s.over=[]
        for (t,a,b,a2,b2) in s.cr: s.over.append(s.arc[(a if t=='+' else b)[0]])
    def lk(s):
        m=[[0]*s.mu for _ in range(s.mu)]
        for k,(t,a,b,_,_) in enumerate(s.cr):
            i,j=s.comp[a[0]],s.comp[b[0]]; m[i][j]+=s.sign[k]
            if i!=j: m[j][i]+=s.sign[k]
        return [[m[i][j] if i==j else m[i][j]//2 for j in range(s.mu)] for i in range(s.mu)]  # diagonal: self-writhe
    def relations(s):
        for first,un in s.pas:
            for j,k in enumerate(un):
                yield first+j, s.over[k], s.sign[k], first+(j+1)%len(un)
    def alex(s,rnd=random):
        """nullity beta(L)=arcs-rank-1 with the variables t_j at random values modulo 2^61-1"""
        t=[rnd.randrange(2,P) for _ in range(s.mu)]; n=len(s.arccomp); rows=[]
        tv=lambda a:t[s.arccomp[a]]
        for i,o,e,u in s.relations():
            r={}
            def ad(a,v): r[a]=(r.get(a,0)+v)%P
            if e>0: ad(o,1-tv(i)); ad(u,tv(o)); ad(i,-1)        # o u = i o
            else: ad(u,1); ad(o,tv(u)-1); ad(i,-tv(o))          # u o = o i
            rows.append(r)
        piv={}
        for r in rows:
            r={k:v for k,v in r.items() if v}
            while r:
                k=min(r)
                if k not in piv:
                    iv=pow(r[k],P-2,P); piv[k]={a:v*iv%P for a,v in r.items()}; break
                f=r[k]
                for a,v in piv[k].items():
                    z=(r.get(a,0)-f*v)%P
                    if z: r[a]=z
                    else: r.pop(a,None)
        return n-len(piv)-1
    def milnor(s,q,repeat=False):
        """first non-vanishing Milnor numbers of length <= q: returns (length, number, example) or None.
        repeat=False: only sequences without repeated index in the Magnus monomials."""
        d=q-1
        def mul(a,b):
            r={}
            for x,v in a.items():
                for y,w in b.items():
                    if len(x)+len(y)>d or (not repeat and set(x)&set(y)): continue
                    z=x+y; r[z]=r.get(z,0)+v*w
            return {k:v for k,v in r.items() if v}
        def inv(a):
            N={k:-v for k,v in a.items() if k}; r={():1}; p={():1}
            while True:
                p=mul(p,N)
                if not p: return r
                for k,v in p.items(): r[k]=r.get(k,0)+v
        base=[{():1,(c,):1} for c in range(s.mu)]
        arcs=[base[c] for c in s.arccomp]
        for it in range(d+1):
            ainv=[inv(a) for a in arcs]; new=list(arcs); lon=[]
            for c,(first,un) in enumerate(s.pas):
                l={():1}; li={():1}
                for j,k in enumerate(un):
                    o=s.over[k]; x,y=(arcs[o],ainv[o]) if s.sign[k]>0 else (ainv[o],arcs[o])
                    l=mul(l,x); li=mul(y,li)
                    if j+1<len(un): new[first+j+1]=mul(li,mul(base[c],l))
                lon.append(l)
            if new==arcs and it: break
            arcs=new
        lk=s.lk(); best=None
        for c in range(s.mu):
            l=lon[c]; w=lk[c][c]; b=base[c] if w<0 else inv(base[c])
            for _ in range(abs(w)): l=mul(l,b)
            for k,v in l.items():
                if k and v and (repeat or c not in k):
                    if best is None or len(k)+1<best[0]: best=[len(k)+1,0,None]
                    if len(k)+1==best[0]: best[1]+=1; best[2]=best[2] or (tuple(x+1 for x in k)+(c+1,),v)
        return best
    def out(s,tag): return tag+' '+' '.join('%s %d'%e for e in s.ev)
def braid(n,w):
    ev=[('u',i) for i in range(n)]            # nested cups: positions 0..n-1 go up, n..2n-1 are the closing strands
    ev+=[('+' if l>0 else '-',abs(l)-1) for l in w]
    return ev+[('n',i) for i in reversed(range(n))]
def plat(n,w):                                 # n bridges
    return [('u',2*i) for i in range(n)]+[('+' if l>0 else '-',abs(l)-1) for l in w]+[('n',0)]*n
def twist(i,k): return [('+' if k>0 else '-',i)]*(2*abs(k))
def clasp(i,t): return [('u',i+1),(t,i),(t,i+2),('n',i+1)]
def double(ev,kind,rnd=random):
    """kind: dict component -> 'B' (Bing double) or 'W' (untwisted Whitehead double) or absent (unchanged)"""
    L=Link(ev); lk=L.lk(); wid=lambda h:2 if kind.get(L.comp[h[0]]) else 1
    out=[]; done=set(); lev=L.levels
    for e,(t,i) in enumerate(ev):
        ref=lev[e] if t!='u' else lev[e+1]
        off=sum(wid(h) for h in ref[:i])
        if t=='u':
            m=wid(ref[i]); c=L.comp[ref[i][0]]
            out+=[('u',off+k) for k in range(m)]
            if m==2 and c not in done:
                done.add(c); out+=twist(off,-lk[c][c])
                if kind[c]=='W': out+=clasp(off,rnd.choice('+-'))
                else: out+=[('BING',off)]
        elif t=='n': out+=[('n',off+k) for k in reversed(range(wid(ref[i])))]
        else:
            p,q=wid(ref[i]),wid(ref[i+1])
            for a in reversed(range(p)):
                for b in range(q): out.append((t,off+a+b))
    # resolve the Bing tangles: two clasps, the second chosen so that the two new components have linking number 0
    while any(t=='BING' for t,_ in out):
        k=[t for t,_ in out].index('BING'); i=out[k][1]
        rest=[('+',0)]*0
        x=rnd.choice('+-'); y='-' if x=='+' else '+'
        out[k:k+1]=clasp(i,x)+clasp(i,y)
    return out
def fuse(ev,rnd,length=4):
    """band between two different components: isotopy by a random braid word, then a saddle, then the inverse word"""
    L=Link(ev)
    for _ in range(1000):
        e=rnd.randrange(1,len(ev)); m=len(L.levels[e])
        if m<4: continue
        w=[(rnd.choice('+-'),rnd.randrange(m-1)) for _ in range(rnd.randint(0,length))]
        cur=list(L.levels[e])
        for _,i in w: cur[i],cur[i+1]=cur[i+1],cur[i]
        c=[i for i in range(m-1) if L.comp[cur[i][0]]!=L.comp[cur[i+1][0]]]
        if not c: continue
        i=rnd.choice(c)
        iw=[('-' if t=='+' else '+',j) for t,j in reversed(w)]
        return ev[:e]+w+[('n',i),('u',i)]+iw+ev[e:]
