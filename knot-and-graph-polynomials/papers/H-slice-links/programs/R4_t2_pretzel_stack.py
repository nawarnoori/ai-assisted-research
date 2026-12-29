import random,sys
from fractions import Fraction
from R4_lib import *
from R4_alex import alex_lead
from R4_t3b import M3
mode,seed,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); random.seed(seed); cnt={}
def c(k): cnt[k]=cnt.get(k,0)+1
def pretzel(p):
    r=len(p); ev=[('u',0)]+[('u',2*j+1) for j in range(r-1)]
    for j,x in enumerate(p): ev+=[('x',2*j,1 if x>0 else -1)]*abs(x)
    return ev+[('n',2*j+1) for j in range(r-2,-1,-1)]+[('n',0)]
rho=[1,-3,-2,3,1,-2,-3,1,2,2]
def factor():
    # a partial closure (strands 3,4 closed) of a random conjugate/rotation/mirror of the word of (18.10), or of a random braid
    w=list(rho) if random.random()<.75 else [random.choice([-1,1])*random.randint(1,3) for _ in range(random.randint(4,12))]
    k=random.randrange(len(w)); w=w[k:]+w[:k]
    if random.random()<.5: w=[-x for x in w]
    if random.random()<.5: w=w[::-1]
    g=[random.choice([-1,1])*random.randint(1,3) for _ in range(random.randint(0,3))]
    return g+w+[-x for x in g[::-1]]
def fac_ev(w): return [('u',2),('u',3)]+[('x',abs(a)-1,1 if a>0 else -1) for a in w]+[('n',3),('n',2)]
seen=set(); tried=0
# self-test of alex_lead
assert alex_lead(Dia(braid_closure([1,-2,1,-2,-2],3)))[0]==3 and abs(alex_lead(Dia(braid_closure([1,-2,1,-2,-2],3)))[1])==1
v,l=alex_lead(Dia(braid_closure(rho,4))); assert v==3 and abs(l)==4,(v,l)
while cnt.get('links',0)<N:
    tried+=1
    if mode=='pretzel':
        r=random.choice([3,4,4,5,5]); p=[random.choice([-1,1])*random.randint(2,12) for _ in range(r-1)]
        s=-sum(Fraction(1,x) for x in p)
        if s==0 or abs(s.numerator)!=1 or not 2<=s.denominator<=14: continue
        p.append(int(1/s)); random.shuffle(p)
        if tuple(p) in seen: continue
        seen.add(tuple(p)); ev=pretzel(p)
    else:
        p=None; ev=[('u',0),('u',1)]
        for _ in range(random.randint(1,4)): ev+=fac_ev(factor())
        ev+=[('n',1),('n',0)]
    D=Dia(ev)
    if D.mu!=2 or D.lk[0,1]: continue
    w=divW(D.V(),2)
    if w is None: c('W does not exist'); continue
    c('links'); k,a3=alex_lead(D); a3=abs(a3) if k==3 else 0
    v=pmul(Dia(D.sub([0])).V(),Dia(D.sub([1])).V()); v={a//2:b for a,b in v.items()}
    d=ev1(w)-ev1(v); assert a3%4==0 and (d-4*a3)%32==0,(ev,a3,d)
    q=pdiv(padd(w,v,-1),M3); assert q is not None and abs(sum(q.values()))==a3//4,(ev,a3,q); assert d==-16*ev1(q)
    c('a3=0' if a3==0 else 'a3=4 mod 8' if a3%8 else 'a3=0 mod 8, not 0'); cnt['max a3']=max(cnt.get('max a3',0),a3)
    if d: c('W!=v')
print(mode,seed,cnt)
