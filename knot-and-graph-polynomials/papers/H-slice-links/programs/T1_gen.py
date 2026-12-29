"""Test links for the congruence modulo 32, as event lists (format of T1_w.cpp). argv: family seed count maxwidth
ribbon   : trivial link joined by random bands (fusions): ribbon by construction
infrib   : the same, then 1-2 groups of 2-3 adjacent strands with linking number 0 to the group boundary are tied into a 0-framed knot (infection);
           the infecting knot is usually not slice.  (M) holds by proof; not ribbon by construction
cable    : 0-framed 2- and 3-cables of knots (boundary links)
wdouble  : Whitehead doubles of random links, some components with knots tied in, then fusions (homology boundary links)
bdouble  : Bing doubles of knots and of boundary links, then fusions
control  : random closed braids and plats with linking numbers 0 ((M) usually false)"""
import sys,random
sys.path.insert(0,'.'); from S2_links import Link,braid,plat,twist,double,fuse
fam,seed,N,MW=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); rnd=random.Random(fam+str(seed))
KN={'3_1':(2,[1,1,1]),'3_1m':(2,[-1,-1,-1]),'4_1':(3,[1,-2,1,-2]),'5_1':(2,[1]*5),'5_2':(3,[1,1,1,2,-1,2]),'6_1':(4,[1,1,2,-1,-3,2,-3]),'6_2':(3,[-1,-1,-1,2,-1,2]),'7_1':(2,[-1]*7)}
def width(ev):
    m=c=0
    for t,_ in ev: c+={'u':2,'n':-2}.get(t,0); m=max(m,c)
    return m
def tie(ev,k,p,m,kn):
    """tie strands p..p+m-1 at level k into the long knot kn, framing 0"""
    n,w=KN[kn]; out=[]
    for j in range(n-1): out+=[('u',p+m*(j+1)+i) for i in range(m)]     # n-1 returning strands, nested
    # place of strands now: 0..n-1 groups go up, n..2n-2 return
    for l in w:
        i=abs(l)-1; t='+' if l>0 else '-'
        for a in reversed(range(m)): out+=[(t,p+m*i+a+b) for b in range(m)]
    for j in reversed(range(n-1)): out+=[('n',p+m*(j+1)+i) for i in reversed(range(m))]
    wr=sum(1 if l>0 else -1 for l in w)
    ft=[('-' if wr>0 else '+',p+j) for j in range(m-1)]*(m*abs(wr))
    return ev[:k]+out+ft+ev[k:]
def cups(c): return [('u',2*i) for i in range(c)]+[('n',0)]*c
def spots(ev,m):
    L=Link(ev); r=[]
    for k in range(1,len(ev)):
        l=L.levels[k]
        for p in range(len(l)-m+1):
            r.append((k,p))
    return r
def balanced(ev,k,p,m):
    """the tied strands must have total signed intersection 0 with the disc for every component: then the curve is in the commutator subgroup"""
    L=Link(ev); l=L.levels[k]; c={}
    for h in l[p:p+m]:
        # h=(segment,end): the strand goes up if the segment is entered at the other end
        c[L.comp[h[0]]]=c.get(L.comp[h[0]],0)+(1 if L.dir[h[0]]!=h[1] else -1)
    return all(v==0 for v in c.values())
def ribbon(mu,b,ln):
    while True:
        ev=cups(mu+b)
        for _ in range(b):
            ev=fuse(ev,rnd,ln)
            if ev is None: break
        if ev and Link(ev).mu==mu: return ev
seen=0
while seen<N:
    if fam in('ribbon','infrib'):
        mu=rnd.choice([2,2,2,3,3,4]); ev=ribbon(mu,rnd.randint(1,4),rnd.randint(4,12)); name='rib'
        if fam=='infrib':
            for _ in range(rnd.randint(1,2)):
                m=rnd.choice([1,2,2,2,3,4]); sp=spots(ev,m)
                if m==1: k,p=rnd.choice(sp)
                else:
                    sp=[s for s in rnd.sample(sp,min(len(sp),60)) if balanced(ev,s[0],s[1],m)]
                    if not sp: continue
                    k,p=rnd.choice(sp)
                kn=rnd.choice(list(KN)); e=tie(ev,k,p,m,kn)
                if width(e)<=MW: ev=e; name+='.%d(%s)'%(m,kn)
    elif fam=='cable':
        kn=rnd.choice(list(KN)); m=rnd.choice([2,2,3]); ev=cups(m)
        ev=[('u',i) for i in range(m)]+[('n',i) for i in reversed(range(m))]; ev=tie(ev,m,0,m,kn); name='cable%d(%s)'%(m,kn)
        if rnd.random()<.6:
            sp=spots(ev,2); sp=[s for s in rnd.sample(sp,min(len(sp),60)) if balanced(ev,*s,2)]
            if sp:
                k2=rnd.choice(list(KN)); e=tie(ev,*rnd.choice(sp),2,k2)
                if width(e)<=MW: ev=e; name+='.2(%s)'%k2
    elif fam in('wdouble','bdouble'):
        n=rnd.choice([2,2,3]); ev=braid(n,[rnd.choice([1,-1])*rnd.randint(1,n-1) for _ in range(rnd.randint(2,8))]); mu=Link(ev).mu
        if fam=='wdouble':
            if mu<2: continue
            ev=double(ev,{c:'W' for c in range(mu)},rnd); name='W%d'%mu
        else:
            if mu>1: ev=double(ev,{c:'W' for c in range(mu)},rnd)
            ev=double(ev,{c:'B' for c in range(Link(ev).mu)},rnd) if width(ev)*2<=MW else ev; name='B%d'%mu
        while Link(ev).mu>2 and rnd.random()<.7:
            e=fuse(ev,rnd,6)
            if e is None: break
            ev=e; name+='.f'
        for _ in range(rnd.randint(0,2)):
            k,p=rnd.choice(spots(ev,1)); kn=rnd.choice(list(KN)); e=tie(ev,k,p,1,kn)
            if width(e)<=MW: ev=e; name+='.1(%s)'%kn
    else:
        n=rnd.choice([3,3,4]); ev=braid(n,[rnd.choice([1,-1])*rnd.randint(1,n-1) for _ in range(rnd.randint(6,16))]) if rnd.random()<.5 else plat(n,[rnd.choice([1,-1])*rnd.randint(1,2*n-2) for _ in range(rnd.randint(8,20))]); name='rand'
    if width(ev)>MW: continue
    L=Link(ev)
    if L.mu<2 or L.mu>5: continue
    lk=L.lk()
    if any(lk[i][j] for i in range(L.mu) for j in range(i)):
        assert fam=='control'; continue
    seen+=1; print(L.out('%s%d_%d:%s'%(fam,seed,seen,name)))
