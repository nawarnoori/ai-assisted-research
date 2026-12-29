"""Own link library of the second referee: diagrams as event lists, cabling, doubles, exact W(-1)."""
import random, subprocess, itertools, os
HERE=os.path.dirname(os.path.abspath(__file__))
def braid(n,w):
    """Closure of a braid word (nonzero integers) with n strands; the strands 0..n-1 carry the braid."""
    return [('u',i) for i in range(n)]+[('+' if x>0 else '-',abs(x)-1) for x in w]+[('n',i) for i in reversed(range(n))]
def trace(ev):
    """Returns (number of components, comp of every arc slot, direction, crossing list).
    Every strand between events is a node; nodes are joined by union with orientation."""
    cur=[];adj=[];cross=[]                     # node = maximal strand from cup/cap to cap; each has a bottom and a top end
    nid=0;top={};bot={}
    for t,(k,a) in enumerate(ev):
        if k=='u':
            bot[nid]=nid+1;bot[nid+1]=nid;cur[a:a]=[nid,nid+1];nid+=2
        elif k=='n':
            x,y=cur[a],cur[a+1];top[x]=y;top[y]=x;del cur[a:a+2]
        else:
            x,y=cur[a],cur[a+1];cross.append((t,k,x,y));cur[a],cur[a+1]=y,x
    assert not cur
    comp={};d={};c=0
    for s in range(nid):
        if s in comp: continue
        x=s;up=1
        while x not in comp:
            comp[x]=c;d[x]=up
            x=top[x] if up==1 else bot[x]; up=-up
        c+=1
    return c,comp,d,cross
def annotate(ev):
    """component of the strands at the position of each event"""
    c,comp,d,cross=trace(ev);cur=[];nid=0;st=[]
    for k,a in ev:
        if k=='u': cur[a:a]=[nid,nid+1];nid+=2;st.append(list(cur))
        elif k=='n': st.append(list(cur));del cur[a:a+2]
        else: st.append(list(cur));cur[a],cur[a+1]=cur[a+1],cur[a]
    return c,comp,d,cross,st
def link_data(ev):
    c,comp,d,cross=trace(ev);w=0;lk=[[0]*c for _ in range(c)]
    for t,k,x,y in cross:
        s=(1 if k=='+' else -1)*d[x]*d[y];w+=s
        i,j=comp[x],comp[y]
        if i==j: lk[i][i]+=s
        else: lk[i][j]+=s;lk[j][i]+=s
    for i in range(c):
        for j in range(c):
            if i!=j: assert lk[i][j]%2==0;lk[i][j]//=2
    return c,w,lk
def cable(ev,mult,ins={}):
    """Replace every strand of component i by mult[i] parallel strands (0 deletes it).
    ins[(t,i)]: function p -> events on the parallel strands starting at p, put just after event t on the first strand of component i there."""
    c,comp,d,cross,st=annotate(ev);out=[]
    for t,(k,a) in enumerate(ev):
        s=st[t];pos=sum(mult[comp[x]] for x in s[:a]);m1=mult[comp[s[a]]];m2=mult[comp[s[a+1]]]
        if k=='u': out+=[('u',pos+j) for j in range(m1)];new=s
        elif k=='n': out+=[('n',pos+j) for j in reversed(range(m1))];new=s[:a]+s[a+2:]
        else:
            for q in range(m2):
                for p in range(m1): out.append((k,pos+q+m1-1-p))
            new=s[:a]+[s[a+1],s[a]]+s[a+2:]
        for (tt,i),f in ins.items():
            if tt==t:
                j=[n for n,x in enumerate(new) if comp[x]==i][0]
                out+=f(sum(mult[comp[x]] for x in new[:j]))
    return out
def fulltwist(m,p,k):
    s='+' if k>0 else '-'
    return [(s,p+i) for _ in range(m*abs(k)) for i in range(m-1)]
def clasp(p,e): return [('u',p+1),(e,p),(e,p+2),('n',p+1)]
def double(ev,which,rnd,framing=0,clasps=1,signs=None):
    """Whitehead (1 clasp) or Bing (2 clasps) double of the components in 'which', others kept."""
    c,w,lk=link_data(ev);mult=[2 if i in which else 1 for i in range(c)];ins={}
    _,comp,_,_,st=annotate(ev)
    for i in which:
        ts=[t for t in range(len(ev)) if (lambda new:any(comp[x]==i for x in new))(after(ev,t,st))]
        fr=framing[i] if isinstance(framing,dict) else framing
        pick=rnd.sample(ts,min(clasps,len(ts)))
        for n,t in enumerate(pick):
            e=signs[n] if signs else rnd.choice('+-');k=fr-lk[i][i] if n==0 else 0
            ins[(t,i)]=(lambda p,e=e,k=k:(fulltwist(2,p,k) if k else [])+clasp(p,e))
    return cable(ev,mult,ins)
def after(ev,t,st):
    k,a=ev[t];s=st[t]
    if k=='u':return s
    if k=='n':return s[:a]+s[a+2:]
    return s[:a]+[s[a+1],s[a]]+s[a+2:]
def sub(ev,keep):
    c=trace(ev)[0];return cable(ev,[1 if i in keep else 0 for i in range(c)])
def longknot(rnd,L):
    """random 2-bridge long knot as events on 3 strands: cup(1), word, cap(1), with one strand; returns (events,writhe)"""
    while True:
        w=[rnd.choice((1,-1))*rnd.choice((1,2)) for _ in range(L)]
        perm=[0,1,2]
        for x in w: perm[abs(x)-1],perm[abs(x)]=perm[abs(x)],perm[abs(x)-1]
        if perm[0]==0: continue               # the open strand has to run through the cup
        ev=[('u',1)]+[('+' if x>0 else '-',abs(x)-1) for x in w]+[('n',1)]
        full=[('u',0)]+ev+[('n',0)]
        c,wr,_=link_data(full)
        if c==1: return ev,wr
def infect(ev,t,p,m,K,wr):
    """tie the m strands starting at position p after event t into the 0-framed long knot K"""
    loc=[]
    full=[('u',0)]+K+[('n',0)]
    cab=cable(full,[m]);loc=cab[m:len(cab)-m]
    shifted=[(k,a+p) for k,a in loc]+[(k,a) for k,a in (fulltwist(m,p,-wr) if wr and m>1 else [])]
    return ev[:t+1]+shifted+ev[t+1:]
def text(name,ev): return name+' '+' '.join(k+' '+str(a) for k,a in ev)
def brackets(items):
    """items: list of (name, events) -> dict of polynomials {exponent of A: coefficient}"""
    r=subprocess.run([HERE+'/T5_bracket'],input='\n'.join(text(n,e) for n,e in items)+'\n',capture_output=True,text=True,check=True)
    out={}
    for l in r.stdout.splitlines():
        f=l.split();lo=int(f[1]);out[f[0]]={lo+2*i:int(x) for i,x in enumerate(f[2:]) if int(x)}
    return out
def jones(br,w):
    """Jones polynomial in s=t^(1/2): V = (-A^3)^(-w) <D> / (-A^2-A^-2), A=t^(-1/4)"""
    p={e-3*w:c*(-1)**(w%2) for e,c in br.items()}
    p=divide(p,{2:-1,-2:-1});assert p is not None
    return {-e//2:c for e,c in p.items()} if all(e%2==0 for e in p) else None
def divide(p,q):
    p=dict(p);r={};hq=max(q);lp=min(p)
    while p:
        h=max(p);c=p[h];assert c%q[hq]==0;e=h-hq
        if e<lp-min(q): return None
        r[e]=c//q[hq]
        for k,x in q.items():
            p[k+e]=p.get(k+e,0)-r[e]*x
            if p[k+e]==0: del p[k+e]
    return r
def W(V,mu):
    for _ in range(mu-1):
        V=divide(V,{1:-1,-1:-1})
        if V is None: return None
    return V
def at(V,sgn):                                 # value at t=sgn; V must be in integer powers of t
    assert all(e%2==0 for e in V),V
    return sum(c*(sgn if (e//2)%2 else 1) for e,c in V.items())
def analyse(ev_list):
    """exact data for all nonempty sublinks: list of dict subset -> W(-1) (None if W is not a Laurent polynomial)"""
    items=[];meta={}
    for n,ev in enumerate(ev_list):
        c=trace(ev)[0]
        for r in range(1,c+1):
            for S in itertools.combinations(range(c),r):
                e=ev if r==c else sub(ev,S)
                nm='%d_%s'%(n,'.'.join(map(str,S)));items.append((nm,e));meta[nm]=(n,S,link_data(e)[1])
    br=brackets(items);res=[{} for _ in ev_list]
    for nm,(n,S,w) in meta.items():
        V=jones(br[nm],w);assert sum(V.values())==(-2)**(len(S)-1),(nm,sum(V.values()))
        X=W(V,len(S));res[n][S]=None if X is None else at(X,-1)
        if X is not None: assert at(X,1)==1
    return res
