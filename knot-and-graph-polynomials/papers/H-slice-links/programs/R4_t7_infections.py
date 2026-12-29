# Trivial links with mu=3,4 (and 2) infected by trefoil / figure-eight / mirror along random curves (Milnor invariants vanish by Lemma 3.5).
# Tests Theorem 1, 3, 4, Theorem 4 modulo 128 and 256, and the divisibility of Y_S-Y'_S.
import random,sys,time
from itertools import combinations
from R4_lib import *
from R4_t3b import mulp
seed,mu,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); random.seed(seed); cnt={}; t0=time.time()
def c(k): cnt[k]=cnt.get(k,0)+1
def long_cable(off,m,word,n):
    """m parallel strands at places off.. pass through the long knot (closure of the braid word on n strands, first strand open), framing 0"""
    ev=[]; 
    for s in range(1,n): ev+=[('u',off+m*s+j) for j in range(m)]
    # writhe of the knot braid = exponent sum (all strands parallel upwards)
    for a in word:
        i,e=abs(a)-1,1 if a>0 else -1
        for r in range(m-1,-1,-1):
            for q in range(m): ev.append(('x',off+m*i+r+q,e))
    for s in range(n-1,0,-1): ev+=[('n',off+m*s+j) for j in range(m-1,-1,-1)]
    w=sum(1 if a>0 else -1 for a in word)
    for _ in range(abs(w)*m): ev+=[('x',off+j,-1 if w>0 else 1) for j in range(m-1)]
    return ev
K=[([1,1,1],2),([-1,-1,-1],2),([1,-2,1,-2],3)]
B2=[1]
def M(r):
    m=[1]
    for _ in range(2*r): m=mulp(m,[-1,1])
    return mulp(mulp(m,[1,1,1]),[1,0,1])
full=tuple(range(mu)); seen=set()
while time.time()-t0<T:
    ev=[('u',i) for i in range(mu)]
    for _ in range(random.choice([1,1,2,2,3])):
        g=[random.choice([-1,1])*random.randint(1,mu-1) for _ in range(random.randint(0,5))]
        m=random.choice([2,2,3]) if mu>=3 else 2; word,n=random.choice(K if m==2 else K[:2]); off=random.randint(0,mu-m)
        ev+=[('x',abs(a)-1,1 if a>0 else -1) for a in g]+long_cable(off,m,word,n)+[('x',abs(a)-1,-1 if a>0 else 1) for a in g[::-1]]
    ev+=[('n',i) for i in range(mu-1,-1,-1)]
    D=Dia(ev); assert D.mu==mu and not any(D.lk.values())
    W=W_all(D); assert all(x is not None for x in W.values()); w=W[full]; assert sum(w.values())==1 and ev1(w)%2
    c('links'); key=tuple(sorted(w.items()))
    if key not in seen: seen.add(key); c('distinct W')
    pr={():{0:1}}
    for r in range(1,mu+1):
        for S in combinations(full,r): pr[S]=pmul(pr[S[:-1]],W[S[-1],])
    d=ev1(w)-ev1(pr[full]); assert d%32==0
    if d: c('W!=prod')
    if ev1(w)%8!=1: c('W != 1 mod 8')
    if d%64: c('W-prod=32 mod 64')
    e=d-sum(ev1(W[p])-ev1(pr[p]) for p in combinations(full,2)); assert e%128==0
    if e: c('sides of Thm 4 differ')
    if e%256: c('sides differ mod 256')
    for r in range(2,mu+1):
        for S in combinations(full,r):
            y={}
            for q in range(r+1):
                for U in combinations(S,q): y=padd(y,padd(W[U],pr[U],-1),(-1)**(r-q))
            assert pdiv(y,M(r)) is not None
            if y and r>=3: c('Y_S-Y\'_S != 0 for |S|=3+')
print(seed,mu,cnt)
