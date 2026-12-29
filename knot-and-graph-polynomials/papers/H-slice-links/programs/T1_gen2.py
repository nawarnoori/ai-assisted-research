"""argv: family seed count maxwidth.  Base link: closure of a product of b conjugates h s_i^{+-1} h^{-1} in the n-braid group with n-b components
(b bands joining n trivial discs, each band between different components: a ribbon link by construction).
ribbr : the base link itself.
infr  : base link, 1-2 groups of 2-3 strands tied into 0-framed knots from KN (usually not slice): (M) holds by proof.
topsl : base link, 2 strands tied into an untwisted Whitehead double of 3_1, 3_1 mirror or 4_1 (Alexander polynomial 1, so topologically slice by Freedman):
        the link is topologically concordant to the base link, so it bounds disjoint locally flat discs; not known to me to be smoothly slice."""
import sys,random
sys.path.insert(0,'.'); from S2_links import Link,braid,double
fam,seed,N,MW=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); rnd=random.Random(fam+str(seed))
KN={'3_1':(2,[1,1,1]),'3_1m':(2,[-1,-1,-1]),'4_1':(3,[1,-2,1,-2]),'5_1':(2,[1]*5),'5_2':(3,[1,1,1,2,-1,2]),'6_1':(4,[1,1,2,-1,-3,2,-3]),'6_2':(3,[-1,-1,-1,2,-1,2]),'7_1':(2,[-1]*7)}
def width(ev):
    m=c=0
    for t,_ in ev: c+={'u':2,'n':-2}.get(t,0); m=max(m,c)
    return m
def tie(ev,k,p,m,K):
    """strands p..p+m-1 at level k are summed with the 0-framed m-cable of the closed knot K (events)"""
    L=Link(K); assert L.mu==1; wr=L.lk()[0][0]; out=[]; q=p+m
    kk=min(range(1,len(K)),key=lambda j:len(L.levels[j]))
    for j,(t,i) in enumerate(K):
        if j==kk:                                             # m nested saddles between the strands and the leftmost strand of K
            out+=[('n',q-1-a) for a in range(m)]+[('u',p+a) for a in range(m)]
        if t=='u': out+=[('u',q+m*i+a) for a in range(m)]
        elif t=='n': out+=[('n',q+m*i+a) for a in reversed(range(m))]
        else:
            for a in reversed(range(m)): out+=[(t,q+m*i+a+b) for b in range(m)]
    ft=[('-' if wr>0 else '+',p+j) for j in range(m-1)]*(m*abs(wr))
    return ev[:k]+out+ft+ev[k:]
def base():
    while True:
        mu=rnd.choice([2,2,2,3,3,4]); b=rnd.randint(1,3); n=mu+b
        if 2*n>MW: continue
        w=[]
        for _ in range(b):
            h=[rnd.choice([1,-1])*rnd.randint(1,n-1) for _ in range(rnd.randint(2,9))]
            w+=h+[rnd.choice([1,-1])*rnd.randint(1,n-1)]+[-x for x in reversed(h)]
        ev=braid(n,w)
        if Link(ev).mu==mu: return ev
if __name__=='__main__':
    WH={}
    for a in ('3_1','3_1m','4_1'):
        for s in range(6): e=double(braid(*KN[a]),{0:'W'},random.Random(s)); WH['Wh(%s)%s'%(a,s)]=e
    seen=0
    while seen<N:
        ev=base(); name='rb'
        if fam!='ribbr':
            for _ in range(rnd.randint(1,2) if fam=='infr' else 1):
                m=2 if fam=='topsl' else rnd.choice([2,2,3]); L=Link(ev); k=rnd.randrange(1,len(ev)); p0=len(L.levels[k])-m
                if p0<0: continue
                p=rnd.randint(0,p0)
                if fam=='infr': kn=rnd.choice(list(KN)); K=braid(*KN[kn])
                else: kn=rnd.choice(list(WH)); K=WH[kn]
                e=tie(ev,k,p,m,K)
                if width(e)<=MW: ev=e; name+='.%d(%s)'%(m,kn)
            if name=='rb': continue
        L=Link(ev); lk=L.lk(); assert not any(lk[i][j] for i in range(L.mu) for j in range(i))
        seen+=1; print(L.out('%s%d_%d:%s'%(fam,seed,seen,name)))
