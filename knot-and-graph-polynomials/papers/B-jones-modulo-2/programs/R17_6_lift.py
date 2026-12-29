"""Item 6: the lift R + fG of random allowed polynomials satisfies (1) to (5) over Z."""
from R17_lib import *
import random
random.seed(6)
R={}
for k in range(4):
    for n in(0,1):
        p=fam(k,n); R[tuple(sorted(mod(p,2)))]=p; print('family',k+1,'n',n,'conditions',conditions(p))
print('reductions are the eight reference polynomials:',set(R)=={tuple(v) for v in REF.values()})
bad=0
for _ in range(2000):
    r=random.choice(list(REF.values())); g={e:1 for e in range(random.randint(-25,0),random.randint(1,25)) if random.random()<.5}
    q=mod(add({e:1 for e in r},mul(F,g)),2); P=add(R[tuple(r)],mul(F,g))
    bad+= mod(P,2)!=q or not all(conditions(P))
print('random allowed polynomials: 2000, failures',bad)
neg=sum(all(conditions(add(fam(random.randrange(4),0),{random.randint(-5,5):2}))) for _ in range(500))
print('control, one coefficient changed by 2: conditions still true in',neg,'of 500')
