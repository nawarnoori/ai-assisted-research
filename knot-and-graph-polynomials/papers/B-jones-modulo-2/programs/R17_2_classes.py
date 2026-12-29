"""Item 2: the 256 residues, and D2 = D3 = Arf on closed braids that are knots."""
from R17_lib import *
import random
from math import comb
def bc(k,j):
    r=1
    for i in range(j): r*=k-i
    return r//[1,1,2,6][j]
D=lambda p,j: sum(a*bc(e,j) for e,a in p.items())
def cond(p):  # over F_2
    x=[0,0,0]
    for e,a in p.items(): x[e%3]^=a&1
    # value at omega is 1: x0+x1 w+x2 w^2 = 1 with w^2=1+w
    return D(p,0)%2==1 and D(p,1)%2==0 and (x[0]^x[2],x[1]^x[2])==(1,0) and (D(p,2)-D(p,3))%2==0
refs={redF({e:1 for e in v},2) for v in REF.values()}
fams={redF(fam(k,n),2) for k in range(4) for n in(0,1)}
print('eight reference polynomials =',len(refs),'classes; the same as the four families modulo 2:',refs==fams)
good={tuple(m>>i&1 for i in range(8)) for m in range(256) if cond({i:1 for i in range(8) if m>>i&1})}
print('residues of 256 with the four conditions:',len(good),'; equal to the eight classes:',good==refs)
random.seed(5); bad=0
for _ in range(20000):
    p={e:1 for e in range(-30,31) if random.random()<.5}
    bad+= cond(p)!=(redF(p,2) in refs)
print('random Laurent polynomials, exponents -30..30: 20000 tested, disagreements',bad)
# force membership so that the positive side is tested too
bad=0
for _ in range(5000):
    p={e:1 for e in REF[random.choice(list(REF))]}
    g={e:1 for e in range(-20,20) if random.random()<.5}
    bad+= not cond(mod(add(p,mul(F,g)),2))
print('random members of the classes: 5000 tested, failures',bad)
def arf_seifert(w,n):
    """Arf invariant from the Seifert surface of a closed braid: discs and bands.
    q of a loop through two consecutive bands of a column is half the sum of their signs modulo 2;
    loops meet once if they share a band, or lie in neighbouring columns and interleave."""
    loops=[]
    for c in range(1,n):
        pos=[k for k,g in enumerate(w) if abs(g)==c]
        for x,y in zip(pos,pos[1:]): loops.append((c,x,y,((w[x]>0)==(w[y]>0))*1))
    m=len(loops); B=[0]*m; q=[l[3] for l in loops]
    for i,(c,x,y,_) in enumerate(loops):
        for j,(d,z,v,_) in enumerate(loops):
            if i!=j and ((c==d and (x==v or y==z)) or (abs(c-d)==1 and (x<z<y<v or z<x<v<y))): B[i]|=1<<j
    # symplectic reduction over F_2
    vec=[(1<<i,q[i]) for i in range(m)]
    def bil(a,b):
        r=0
        for i in range(m):
            if a>>i&1: r^=bin(B[i]&b).count('1')&1
        return r
    arf=0
    while vec:
        a,qa=vec.pop()
        k=next((i for i,(b,_) in enumerate(vec) if bil(a,b)),None)
        assert k is not None      # the form of a knot is non-degenerate
        b,qb=vec.pop(k); arf^=qa&qb; new=[]
        for c,qc in vec:
            x,y=bil(c,b),bil(c,a)
            # c' = c + x a + y b
            qn=qc^(x&qa)^(y&qb)^(x&y)^(x&bil(c,a))^(y&bil(c,b))
            new.append((c^(a if x else 0)^(b if y else 0),qn))
        vec=new
    return arf
from collections import Counter
N=0; seen=set(); tab=Counter(); wrong=0; bad14=0; mism=0
while len(seen)<2200:
    n=random.randint(2,5); w=[random.choice([1,-1])*random.randint(1,n-1) for _ in range(random.randint(n-1,30))]
    if {abs(g) for g in w}!=set(range(1,n)): continue
    ev=closed_braid(w,n)
    if trace(ev)[0]!=1: continue
    N+=1; V=jones(ev); seen.add(tuple(sorted(V.items())))
    d=determinant(ev)%8; arf=0 if d in(1,7) else 1; assert d%2
    if arf!=arf_seifert(w,n): mism+=1
    if not (D(V,2)%2==D(V,3)%2==arf): wrong+=1
    if not all(conditions(V)) or redF(mod(V,2),2) not in refs: bad14+=1
    tab[arf]+=1
print('knots',N,'with',len(seen),'different Jones polynomials; Arf 0/1:',tab[0],tab[1])
print('Arf from determinant and from Seifert form differ:',mism,'; D2=D3=Arf fails:',wrong,'; ABF conditions or classes fail:',bad14)
