# Links with vanishing Milnor invariants by construction. Tests Theorem 1, Theorems 2-4, and the sharper statement
# Y_S-Y'_S divisible by (t-1)^(2|S|)(t^2+t+1)(t^2+1) for |S|>=2, hence Theorem 4 modulo 128.
import random,sys
from itertools import combinations
from R4_lib import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(seed); cnt={}
def c(k): cnt[k]=cnt.get(k,0)+1
def ribbon_braid(n,b,L):
    w=[]
    for _ in range(b):
        g=[random.choice([-1,1])*random.randint(1,n-1) for _ in range(random.randint(0,L))]
        w+=g+[random.choice([-1,1])*random.randint(1,n-1)]+[-x for x in g[::-1]]
    return w
def rknot():
    while 1:
        n=random.choice([2,3]); w=[random.choice([-1,1])*random.randint(1,n-1) for _ in range(random.randint(3,6))]
        d=Dia(braid_closure(w,n))
        if d.mu==1: return d
def make(kind):
    if kind.startswith('ribbon'):
        n,b={2:(4,2),3:(5,2),4:(5,1)}[int(kind[-1])] if random.random()<.8 else {2:(3,1),3:(4,1),4:(5,1)}[int(kind[-1])]
        return Dia(braid_closure(ribbon_braid(n,b,4),n)),n-b,True
    if kind.startswith('parallel'):    # boundary links: parallels with framing 0 of a knot
        m=int(kind[-1]); return Dia(expand(cable(rknot(),[m]))),m,False
    if kind=='bing of boundary': # Bing double of one component of a 2-parallel (Milnor invariants vanish: parallel is a boundary link)
        d=Dia(expand(cable(Dia(braid_closure([random.choice([-1,1])]*3,2)),[2]))); e=random.choice([1,-1]); return Dia(bing(d,{0},(e,-e))),3,False
    if kind=='bing knot':
        e=random.choice([1,-1]); return Dia(bing(rknot(),{0},(e,-e))),2,False
    if kind=='whitehead of ribbon':
        d=Dia(braid_closure(ribbon_braid(3,1,3),3)); return Dia(whitehead(d,{random.randint(0,1)},random.choice([1,-1]),random.randint(-2,2))),2,False
    if kind=='cable of ribbon':   # zero-framed parallels of components of a slice link are slice
        d=Dia(braid_closure(ribbon_braid(3,1,3),3)); m=random.choice([[2,1],[1,2]]); return Dia(expand(cable(d,m))),3,True
    if kind=='infected':          # both strands of a component pair of a ribbon braid tied into a knot: 2-parallel of a long knot in the closure
        d=Dia(braid_closure([random.choice([-1,1])]*3,2)); n=random.choice([4]); w=ribbon_braid(n,2,3)
        # open the 2-parallel of the trefoil closure at its first cup and insert it on strands 0,1 of the braid
        ev=[('u',i) for i in range(n)]; cut=random.randint(0,len(w)); word=[('x',abs(a)-1,1 if a>0 else -1) for a in w]
        par=expand(cable(d,[2])); # events u0 u1 ... ; long version: strands come in at the bottom, connect to the last nested caps
        # a long knot K# : bottom strands 0,1 ; then the diagram of K to the right, joined by bands
        k=[]
        # drop the first two cups (outer strand pair of the first cup) and the last two caps, giving a 2-strand cable of a (1,1) tangle
        return None
def mulp(l,m):
    r=[0]*(len(l)+len(m)-1)
    for i,x in enumerate(l):
        for j,y in enumerate(m): r[i+j]+=x*y
    return r
kinds=sys.argv[3].split(',')
i=0; worst={}
while i<N:
    kind=random.choice(kinds); r=make(kind)
    D,mu,slic=r
    if D.mu!=mu: continue
    i+=1
    assert not any(D.lk.values()),(kind,D.lk)
    W=W_all(D); full=tuple(range(mu)); assert all(x is not None for x in W.values()),kind
    w=W[full]; assert sum(w.values())==1 and ev1(w)%2; c(kind+f' mu={mu}')
    pr={():{0:1}}
    for r_ in range(1,mu+1):
        for T in combinations(full,r_): pr[T]=pmul(pr[T[:-1]],W[T[-1],])
    d=ev1(w)-ev1(pr[full]); assert d%32==0
    if d: c(kind+' W!=prod')
    if d%64: c('difference = 32 mod 64')
    if slic: assert ev1(w)%8==1
    pairs=sum(ev1(W[p])-ev1(pr[p]) for p in combinations(full,2)); e=d-pairs; assert e%128==0
    if e: c('Thm 4 sides differ'); 
    if e%256: c('Thm 4 sides differ mod 256')
    for r_ in range(2,mu+1):
        for S in combinations(full,r_):
            y={}
            for q in range(r_+1):
                for T in combinations(S,q): y=padd(y,padd(W[T],pr[T],-1),(-1)**(r_-q))
            m=[1]
            for _ in range(2*r_): m=mulp(m,[-1,1])
            m=mulp(mulp(m,[1,1,1]),[1,0,1]); assert pdiv(y,m) is not None,(kind,S)
print(seed,cnt)
