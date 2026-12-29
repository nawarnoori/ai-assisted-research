# Paper A uses this for the comparison of the rule behind test (b) with direct computation (made by a referee). How to run it: see README.md of the paper folder.
"""Test of the all-tangles rule of ideas/02c (referee E).
python3 E_tangles.py PD_UPTO12 PD_TWO_SEEDS
For a crossing of a knot and a family (fixed twists, one free row of length n), the
bracket B(n) is computed for |n| <= 3N+8 by the two-term recurrence, N being the bound of
the note taken from the exact supports of X and Y. Every n with B(n) = +-A^k modulo p is
recorded and compared with the rule. A sample is drawn as a diagram and computed directly."""
import sys,ast,random
sys.path.insert(0,__file__.rsplit('/',1)[0])
import numpy as np
from E_bracket import bracket,writhe_components,jones,add
random.seed(11)
D={2:-1,-2:-1}
def mul(p,q):
    r={}
    for s,c in p.items(): add(r,q,s,c)
    return r
def plus(p,q): r=dict(p); add(r,q,0); return r
def smooth(pd,j,pairs):
    """bracket of the diagram with crossing j replaced by joining the given positions"""
    x=pd[j]; rest=[list(c) for i,c in enumerate(pd) if i!=j]; ren={}; loops=0
    def f(a):
        while a in ren: a=ren[a]
        return a
    for u,v in pairs:
        a,b=f(x[u]),f(x[v])
        if a==b: loops+=1
        else: ren[a]=b
    rest=[[f(a) for a in c] for c in rest]
    if not rest: return {0:1}
    # circles that meet no crossing cannot occur for these reduced diagrams except as loops
    q=bracket(rest)
    for _ in range(loops): q=mul(D,q)
    return q
# corners of the tangle disc: SW,SE,NE,NW = positions 0,1,2,3 of the crossing removed.
# F joins SW-NW and SE-NE, E joins SW-SE and NW-NE. One more crossing on the right (h) or
# at the bottom (v) of the tangle, of either kind, changes (F, E) coefficients by:
def twist(side,s,v):
    F,E=v
    if side=='h': return (plus(mul({-3*s:-1},F),mul({-s:1},E)),mul({s:1},E))
    return (mul({-s:1},F),plus(mul({s:1},F),mul({3*s:-1},E)))
def draw(pd,j,start,word):
    """planar diagram with crossing j replaced by the tangle; returns (pd, closed circles)"""
    x=pd[j]; c=[tuple(('o',a) for a in q) for i,q in enumerate(pd) if i!=j]; k=[0]
    def new(): k[0]+=1; return ('i',k[0])
    if start=='F': SW=NW=new(); SE=NE=new()
    else: SW=SE=new(); NW=NE=new()
    for side,m in word:
        for _ in range(abs(m)):
            if side=='h': a,b=new(),new(); t=(SE,a,b,NE); SE,NE=a,b
            else: a,b=new(),new(); t=(a,b,SE,SW); SW,SE=a,b
            c.append(t if m>0 else t[1:]+t[:1])
    ren={}; loops=0
    def f(a):
        while a in ren: a=ren[a]
        return a
    for u,v in zip((SW,SE,NE,NW),x):
        a,b=f(u),f(('o',v))
        if a==b: loops+=1
        else: ren[a]=b
    c=[tuple(f(a) for a in q) for q in c]; lab={}
    return [[lab.setdefault(a,len(lab)) for a in q] for q in c],loops
def vec(start,word):
    v=({0:1},{}) if start=='F' else ({},{0:1})
    for side,m in word:
        for _ in range(abs(m)): v=twist(side,1 if m>0 else -1,v)
    return v
def words(tot):
    out=[[]]
    def rec(w,left,sides):
        for sd in sides:
            for m in range(1,left+1):
                for sg in(1,-1):
                    out.append(w+[(sd,sg*m)]); rec(w+[(sd,sg*m)],left-m,'v' if sd=='h' else 'h')
    rec([],tot,'hv'); return out
def families(C):
    out=[]
    for w in words(C):
        for st in 'FE':
            for free in 'hv':
                if w and w[-1][0]==free: continue
                if not w and (st,free) in(('F','h'),('E','v')): continue
                if w and (st,w[0][0]) in(('F','h'),('E','v')): continue
                out.append(('O',st,w,free))
        if w:
            free='v' if w[0][0]=='h' else 'h'
            out.append(('I','E' if free=='h' else 'F',w,free))
    return out
def word_of(fam,n):
    k,st,w,free=fam
    return st,(w+[(free,n)] if k=='O' else [(free,n)]+w)
FAMS=families(2)
H=420; L=2*H+1
def arr(ps,p):
    a=np.zeros((len(ps),L),dtype=np.int64)
    for i,q in enumerate(ps):
        for e,c in q.items(): a[i,e+H]=c%p
    return a
sh=lambda v,k:np.roll(v,k,axis=1)
def run(name,pd,primes,stats):
    jobs=[]
    for j in range(len(pd)):
        PE=smooth(pd,j,((0,1),(2,3))); PF=smooth(pd,j,((0,3),(1,2)))
        for fam in FAMS:
            bs=[]
            for n in(0,1):
                F,E=vec(*word_of(fam,n)); bs.append(plus(mul(F,PF),mul(E,PE)))
            jobs.append((j,fam,bs[0],bs[1]))
    side=np.array([jb[1][3]=='h' for jb in jobs])[:,None]
    always=[]
    for p in primes:
        b0=arr([jb[2] for jb in jobs],p); b1=arr([jb[3] for jb in jobs],p)
        lam=np.where(side,sh(b0,1),-sh(b0,3)); mu=np.where(side,-sh(b0,-3),sh(b0,-1))
        X=(b1-mu)%p; Y=(b1-lam)%p; U=(X!=0)|(Y!=0)
        lo=U.argmax(1); hi=L-1-U[:,::-1].argmax(1); w=hi-lo; N=(w+4)//4+1
        xz=~X.any(1); yz=~Y.any(1); top=int(3*N.max()+8); hits={}
        def look(n,b):
            nz=(b!=0); one=nz.sum(1)==1
            for i in np.nonzero(one)[0]:
                c=b[i][nz[i]][0]
                if c in(1,p-1): hits.setdefault(int(i),[]).append(n)
            stats['values',p]=stats.get(('values',p),0)+len(jobs)
        look(0,b0); look(1,b1); a,b=b0,b1
        for n in range(2,top+1):
            a,b=b,np.where(side,sh(b,1)-sh(b,-3)+sh(a,-2),sh(b,-1)-sh(b,3)+sh(a,2))%p; assert not b[:,:4].any() and not b[:,-4:].any(); look(n,b)
        a,b=b1,b0
        for n in range(-1,-top-1,-1):
            a,b=b,np.where(side,-sh(b,3)+sh(b,-1)+sh(a,2),-sh(b,-3)+sh(b,1)+sh(a,-2))%p; assert not b[:,:4].any() and not b[:,-4:].any(); look(n,b)
        for i,ns in hits.items():
            far=[n for n in ns if abs(n)>N[i]]
            if far:
                assert len(ns)==2*top+1 and (xz[i] or yz[i]),(name,jobs[i][:2],p,ns)
                stats['always',p]=stats.get(('always',p),0)+1; always.append((i,p))
            else:
                stats['finite',p]=stats.get(('finite',p),0)+1
                r=max(abs(n) for n in ns); stats['largest |n| of a finite hit',p]=max(stats.get(('largest |n| of a finite hit',p),0),r)
                stats['largest |n|/N',p]=max(stats.get(('largest |n|/N',p),0),round(r/int(N[i]),2))
        stats['families',p]=stats.get(('families',p),0)+len(jobs); stats['largest N',p]=max(stats.get(('largest N',p),0),int(N.max()))
        stats.setdefault('hits',{})[name,p]={i:(jobs[i][0],jobs[i][1],ns) for i,ns in hits.items()}
    return jobs,always
def value(pd,j,fam,n):
    q,l=draw(pd,j,*word_of(fam,n)); return q,l
if __name__=='__main__':
    K={}
    for l in open(sys.argv[1]):
        n,p=l.split(';'); K[n]=ast.literal_eval(p)
    S={}
    for l in open(sys.argv[2]):
        n,p=l.split(';'); S[n]=ast.literal_eval(p)
    print(len(FAMS),'families (some equal): fixed part of at most 2 crossings, free row on the outside or the inside')
    names=[n for n in K if n[0] in '345678']; rest=[n for n in K if n[0] in '19']
    pick=names+random.sample(rest,20)
    # direct drawings against the coefficient formula
    ok=0
    for _ in range(150):
        n=random.choice(pick); pd=K[n]; j=random.randrange(len(pd)); fam=random.choice(FAMS); m=random.randint(-14,14)
        q,l=draw(pd,j,*word_of(fam,m)); b=bracket(q)
        for _ in range(l): b=mul(D,b)
        F,E=vec(*word_of(fam,m)); r=plus(mul(F,smooth(pd,j,((0,3),(1,2)))),mul(E,smooth(pd,j,((0,1),(2,3)))))
        assert b==r,(n,j,fam,m); ok+=1
    print(ok,'random drawings (|n| <= 14) agree with the coefficient formula')
    st={}; par=0
    for n in pick:
        jobs,al=run(n,K[n],(2,3,5,7),st)
        for i,p in random.sample(al,min(3,len(al))):
            j,fam,_,_=jobs[i]
            for m in(-3,-2,-1,0,1,4):         # V is the same for n and n+2 when every n is a single power
                q1,_=draw(K[n],j,*word_of(fam,m)); q2,_=draw(K[n],j,*word_of(fam,m+2))
                if writhe_components(q1)[1]!=1: assert p in(2,3); continue
                f=lambda V:{e:c%p for e,c in V.items() if c%p}
                assert f(jones(q1))==f(jones(q2)); par+=1
    h=st.pop('hits'); print(len(pick),'knots:')
    for k in sorted(st,key=str): print('  ',k,st[k])
    print('in the families where every n works, V modulo p is the same for n and n+2:',par,'pairs drawn')
    st={}
    for n in S:
        run(n,S[n],(5,7),st)
        for (nm,p),d in st['hits'].items():
            if nm!=n: continue
            for i,(j,fam,ns) in d.items():
                if len(ns)>40: continue
                for m in ns:
                    q,l=draw(S[n],j,*word_of(fam,m)); V=jones(q)
                    if V!={0:1}:
                        assert all((c-(e==0))%p==0 for e,c in V.items()),(n,j,fam,m,V)
                        st['V = 1 mod p, V != 1',p]=st.get(('V = 1 mod p, V != 1',p),0)+1
                        if st['V = 1 mod p, V != 1',p]<4: print('  ',n,'crossing',j,'tangle',word_of(fam,m),'V =',dict(sorted(V.items())))
    st.pop('hits'); print('two seeds of known knots for 5:'); 
    for k in sorted(st,key=str): print('  ',k,st[k])
