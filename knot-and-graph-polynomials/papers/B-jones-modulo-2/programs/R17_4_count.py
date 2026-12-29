"""Item 4: classes modulo (p,f) that meet the ABF conditions, and classes reached by knots."""
from R17_lib import *
import itertools
def fig8(): return closed_braid([1,-2,1,-2],3)
gens={'3_1':jones(closed_braid([1,1,1],2)),'3_1*':jones(closed_braid([-1]*3,2)),
      '4_1':jones(fig8()),'5_1':jones(closed_braid([1]*5,2)),'5_2':jones(K(3,[]))}
for k,v in gens.items(): print(k,v,'i:',ev_quad(v,0,-1),'zeta6 (x+yz):',ev_quad(v,1,-1),conditions(v))
primes=[p for p in range(5,200) if all(p%d for d in range(2,p))]
def mulF(x,y,p):
    fl=[F[i] for i in range(9)]; r=[0]*15
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y): r[i+j]+=a*b
    for k in range(14,7,-1):
        c=r[k]
        if c:
            for i in range(9): r[k-8+i]-=c*fl[i]
    return tuple(z%p for z in r[:8])
allok=True
for p in primes:
    G={1}; todo=[1]
    while todo:
        x=todo.pop()
        for g in(3,-1):
            y=x*g%p
            if y not in G: G.add(y); todo.append(y)
    m=len(G)
    # members of the families that satisfy (1) to (5): tested from the conditions, n in a full range of
    # integers (2n = +-1 +- 3^l, every sign, l below the order of 3), with conditions() deciding
    cls=set(); literal=set()
    for l in range(p-1):
        for s1 in(1,-1):
            for s2 in(1,-1):
                n=(s1+s2*3**l)//2
                for k in range(4):
                    # value at zeta_6 decides; h(z)=2
                    P_=fam(k,n); literal.add(redF(P_,p))
                    if all(conditions(P_)): cls.add(redF(P_,p))
    # closure of the reductions of five small knots under connected sum
    g=[redF(v,p) for v in gens.values()]; one=(1,)+(0,)*7; reach={one}; todo=[one]
    while todo:
        x=todo.pop()
        for y in g:
            z=mulF(x,y,p)
            if z not in reach: reach.add(z); todo.append(z)
    ok=len(cls)==4*m and reach==cls; allok&=ok
    print(p,'m',m,'4m',4*m,'classes from the conditions',len(cls),'classes of sums of 3_1,3_1*,4_1,5_1,5_2',len(reach),'equal',reach==cls,'4p',4*p,'literal reading of 2n=+-1+-3^l:',len(literal),'' if ok else 'FAIL')
print('all primes from 5 to 199:',len(primes),'primes, count 4m and all classes contain knots:',allok)
for p,want in((2,8),(3,10)):
    g=[redF(v,p) for v in gens.values()]; one=(1,)+(0,)*7; reach={one}; todo=[one]
    while todo:
        x=todo.pop()
        for y in g:
            z=mulF(x,y,p)
            if z not in reach: reach.add(z); todo.append(z)
    print('p =',p,': classes of sums of the five knots',len(reach),', expected',want,'; equal to the reductions of the families:',reach=={redF(fam(k,n),p) for k in range(4) for n in range(p)})
# direct search over all polynomials of degree at most 7 over F_p, conditions read in F_p
import numpy as np
for p in(5,7):
    N=p**8; idx=np.arange(N,dtype=np.int64); co=[]
    for _ in range(8): co.append((idx%p).astype(np.int16)); idx//=p
    def quad(b,c):
        x=0;y=0;v=(1,0)
        for i in range(8):
            x=x+co[i]*v[0]; y=y+co[i]*v[1]; v=(c*v[1]%p,(v[0]+b*v[1])%p)
        return x%p,y%p
    ok=(sum(co)%p==1)&(sum(i*co[i] for i in range(8))%p==0)
    x,y=quad(-1,-1); ok&=(x==1)&(y==0)
    x,y=quad(0,-1); ok&=(y==0)&((x==1)|(x==p-1))
    x,y=quad(1,-1); G=sorted({s*3**l%p for s in(1,-1) for l in range(p)})
    ev=(y==0)&np.isin(x,G); od=np.zeros(N,bool)
    for g in G: od|=(x==(-g)%p)&(y==2*g%p)
    ok&=ev|od
    print('direct search over all',N,'polynomials of degree at most 7, p =',p,':',int(ok.sum()))
