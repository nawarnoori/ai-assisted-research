"""Prime 2: S[k,i] = sum_m C(m,i) N[k-m,m]. Tests, planar and non-planar, all weights 1:
 A: 2^(d-k-i) | S[k,i];  B: S[k,i] in 2^(k-i) Fitt_{2k} when d>=2k (full invariant factors);
 C: N[c,m] of fixed parity of c: 2^(d-k-1) | sum over even c, sum over odd c.
Odd p: is there a ratio a:b with p^(d-1) | a N[1,0] + b N[0,1] always?"""
import sys,random
from collections import defaultdict
from math import comb
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)));sys.dont_write_bytecode=True
from U1_lib import *
from U1_planar import make
from U1_first import K,KB,pet
random.seed(4)
def v2(x):
    if x==0:return 10**6
    return (x&-x).bit_length()-1
st=defaultdict(int);ex={};least={}
def test(kind,n,E):
    h=snf(laplacian(n,E,[1]*len(E)));d=sum(x%2==0 for x in h)
    if d<2:return
    N=graph_N(n,E,[1]*len(E));st[kind,"graphs"]+=1;st[kind,"d>=4"]+=d>=4;st[kind,"d>=6"]+=d>=6
    bad=set()
    for k in range(1,d+1):
        for i in range(k+1):
            s=sum(comb(m,i)*N[(k-m,m)] for m in range(k+1))
            if v2(s)<d-k-i: bad.add("A")
            if d>=2*k and not divides(fitt(h,2*k)<<(k-i),s): bad.add("B")
            if kind=="planar": least[d,k,i]=min(least.get((d,k,i),99),v2(s))
        for par in (0,1):
            s=sum(N[(c,k-c)] for c in range(k+1) if c%2==par)
            if v2(s)<d-k-1: bad.add("C")
    for b in bad:
        st[kind,"fails "+b]+=1
        if (kind,b) not in ex or len(E)<len(ex[kind,b][1]): ex[kind,b]=(n,E,h)
ratios={p:set(range(p)) for p in (3,5,7)}
for t in range(9000):
    n,E=make()
    if len(E)>26: continue
    if random.random()<.4:      # doubling edges raises d
        E=[e for e in E for _ in range(random.choice([1,2,2]))]
        if len(E)>34: continue
    test("planar",n,E)
    h=snf(laplacian(n,E,[1]*len(E)))
    for p in (3,5,7):
        if sum(x%p==0 for x in h)==2:
            N=graph_N(n,E,[1]*len(E));a,b=N[(1,0)]%p,N[(0,1)]%p
            ratios[p]={r for r in ratios[p] if (a+r*b)%p==0}
bases=[K(5),KB(3,3),K(6),K(7),pet,KB(3,4),KB(4,4),K(8)]
for t in range(700):
    n,E0=random.choice(bases) if t>=8 else bases[t]
    E=[e for e in E0 for _ in range(1 if t<8 or len(E0)>15 else random.choice([1,1,2,3]))]
    test("K5 with multiplicities" if n==5 else "other non-planar",n,E)
for k in sorted(st): print(k,st[k])
for k in ex: print("smallest",k,ex[k])
print("ratios r with p | N10 + r N01 for all planar graphs with d_p=2:",ratios)
print("least v2(S[k,i]) minus (d-k-i), planar, by (d,k,i):",{k:least[k]-(k[0]-k[1]-k[2]) for k in sorted(least) if k[0]<=8})
