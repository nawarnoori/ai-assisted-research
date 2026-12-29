"""Non-planar graphs with up to 12 vertices: which (c,m) fail; the forest formula; Jaeger's value at p=3."""
import random,itertools
from collections import defaultdict
from U1_lib import *
from U1_first import check,K,KB,pet
from U1_planar import v3,phi
random.seed(11)
def det(M):
    M=[r[:] for r in M];n=len(M);s=1;pv=1      # Bareiss
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//pv
        pv=M[k][k]
    return s*(M[-1][-1] if n else 1)
def forest(n,E,w,c):
    """sum over c marks: single vertices (not 0) and edges avoiding 0, disjoint, sign (-1)^#edges"""
    L=laplacian(n,E,w);ed=[(a,b,x) for (a,b),x in zip(E,w) if a and b and a!=b];tot=0
    for e in range(c+1):
        for M in itertools.combinations(ed,e):
            U=[z for a,b,_ in M for z in (a,b)]
            if len(set(U))<2*e: continue
            f=1
            for _,_,x in M:f*=-x
            for I in itertools.combinations([v for v in range(1,n) if v not in U],c-e):
                R=[v-1 for v in range(1,n) if v not in U and v not in I]
                tot+=f*det([[L[i][j] for j in R] for i in R])
    return tot
bases=[("K5",K(5)),("K33",KB(3,3)),("K6",K(6)),("Petersen",pet),("K34",KB(3,4)),("K44",KB(4,4))]
stat=defaultdict(int);fail=defaultdict(int);three=defaultdict(int);jb=0;ff=0;fc=0
for t in range(2500):
    name,(n,E0)=random.choice(bases);E=[]
    M=random.choice([1,1,2,3,5])
    for a,b in E0:
        z=random.choice([1,1,M,M]) if len(E0)<12 else random.choice([1,1,1,1,1,M])
        if random.random()<.12 and n<12:
            E+=[(a,n),(n,b)];n+=1
        else:E+=[(a,b)]*z
    w=[1]*len(E);h=snf(laplacian(n,E,w));N=graph_N(n,E,w);two,hyp,C=check(N,h)
    stat["graphs"]+=1;stat["Fitt_2!=1"]+=fitt(h,2)!=1;stat["Fitt_4!=1"]+=fitt(h,4)!=1
    stat["two-variable fails"]+=bool(two);stat["hyperbola fails"]+=bool(hyp)
    for k in two: fail[k]+=1
    d=sum(x%3==0 for x in h)
    f=min(d,(d+1)//2+2)
    stat["Thm 1.6 analogue fails"]+=any(2*v3(c)+j<f for j,c in enumerate(C))
    stat["Thm 1.7 analogue fails"]+=any(v3(c)<phi(d,j) for j,c in enumerate(C))
    # Jaeger: T(x,y) with x=-t, t=e^{i pi/3}: (x-1)=-X, (y-1)=-X/t, X^2=3X-3, 1/t = 1-t = 2-X. norm = 3^d
    a=b=0
    def mul(p,q): # in Z[X]/(X^2-3X+3)
        s=p[1]*q[1]; return (p[0]*q[0]-3*s,p[0]*q[1]+p[1]*q[0]+3*s)
    U=(0,-1);V=mul((0,-1),(2,-1))
    pu=[(1,0)];pv=[(1,0)]
    for _ in range(len(E)+1): pu.append(mul(pu[-1],U));pv.append(mul(pv[-1],V))
    for (c,m),x in N.items():
        q=mul(pu[c],pv[m]);a+=x*q[0];b+=x*q[1]
    if a*a+3*a*b+3*b*b!=3**d: jb+=1
    if n<=8 and fc<400:
        fc+=1
        ww=[random.randint(-3,3) or 1 for _ in E];NN=graph_N(n,E,ww)
        for c in (1,2):
            if forest(n,E,ww,c)!=NN.get((c,0),0): ff+=1
print(dict(stat));print("two-variable failures by (c,m):",dict(sorted(fail.items())))
print("violations of |T(-t,-1/t)|^2=3^d at t=e^{i pi/3}:",jb);print("forest formula checked on",fc,"weighted graphs, c=1,2; mismatches",ff)
print("K_n: n, connected unicyclic subgraphs mod n, by the transfer program:",[(n,graph_N(*K(n),[1]*(n*(n-1)//2))[(0,1)]%n) for n in (5,7)])
from math import factorial as fa
from fractions import Fraction as Fr
print("K_p by the cycle-length formula:",[(p,int(sum(Fr(fa(p),fa(p-k))*Fr(p)**(p-k-1)/2 for k in range(3,p+1)))%p,(p-1)//2) for p in (5,7,11,13,17,19)])
n,E=6,KB(3,3)[1];print("K33 N:",{k:v for k,v in graph_N(6,E,[1]*9).items() if sum(k)<=1})
