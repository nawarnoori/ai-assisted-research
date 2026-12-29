"""Checks for U4: (a) Theorem 1 with arbitrary integer weights, 0 included; (b) the replacement of an edge by two
parallel edges with unit weights; (c) the 14-edge graph; (d) wheels and triangles at p=3; (e) the comparison examples."""
import random
from collections import defaultdict
from math import comb
from U1_lib import *
from U1_planar import make
random.seed(27)
def val(x,p):
    if x==0:return 10**6
    k=0
    while x%p==0:x//=p;k+=1
    return k
# (a)
S=defaultdict(int)
while S["non-trivial"]<3000 and S["graphs"]<60000:
    n,E=make()
    if len(E)>22: continue
    M=random.choice([1,2,3,5]);w=[random.choice([0,M,-M,2*M,-2*M,3*M]) if random.random()<.5 else random.randint(-6,6) for _ in E]
    S["graphs"]+=1
    # keep every vertex in the transfer: weight 0 is allowed there because the edge still occurs in the list
    h=snf(laplacian(n,E,w))
    if fitt(h,2) in (1,): continue
    S["non-trivial"]+=1;S["Fitt_2=0"]+=fitt(h,2)==0;S["Fitt_4!=1"]+=fitt(h,4)!=1
    S["some weight shares a prime with Fitt_2"]+=any(x and fitt(h,2)%q==0 and x%q==0 for x in w for q in (2,3,5))
    S["failures"]+=any(not divides(fitt(h,2*(c+m)),v) for (c,m),v in graph_N(n,E,w).items())
print("(a)",dict(S))
# (b) coefficients of F as power series in x up to x^J over F_P, one edge of weight lam*w against two parallel edges
P=(1<<61)-1;J=7
def mul(a,b):
    r=[0]*(J+1)
    for i,x in enumerate(a):
        if x:
            for j in range(J+1-i): r[i+j]=(r[i+j]+x*b[j])%P
    return r
def F(n,E,W):   # subsets; W are power series
    r=n-1;tot=[0]*(J+1);tinv=[P-1]*(J+1)       # 1/t = -(1+x+x^2+...)
    tp=[[1]+[0]*J]
    for _ in range(n): tp.append(mul(tp[-1],tinv))
    def go(i,p,s):
        if i==len(E):
            c=len({p[z] for z in range(n)})-1;m=s[1]-(r-c)
            if c+m<=J:
                q=mul(s[0],tp[c])
                for j in range(J+1-c-m): tot[j+c+m]=(tot[j+c+m]+q[j])%P
            return
        go(i+1,p,s);a,b=E[i];pa,pb=p[a],p[b]
        go(i+1,[pa if z==pb else z for z in p],(mul(s[0],W[i]),s[1]+1))
    go(0,list(range(n)),([1]+[0]*J,0));return tot
ok=0
for _ in range(60):
    n=random.randint(2,4);E=[(i,random.randrange(i)) for i in range(1,n)]+[(random.randrange(n),random.randrange(n)) for _ in range(random.randint(0,3))]
    lam=random.randrange(1,P);w=[random.randint(-6,6) for _ in E];con=lambda z:[z%P]+[0]*J
    A=F(n,E,[con(lam*z) for z in w])
    geo=[pow(-lam,j,P) for j in range(J+1)]     # 1/(1+lam x)
    B=F(n,[E[0]]+E,[con(lam),[lam*(w[0]-1)*g%P for g in geo]]+[con(lam*z) for z in w[1:]])
    assert A==B;ok+=1
print("(b) identities checked:",ok)
# (c)
M=[1,1,-2,2,2,1,2,2,1];E0=[(i,3+j) for i in range(3) for j in range(3)];n=6;E=[]
for (a,b),z in zip(E0,M):
    if z>0:E+=[(a,b)]*z
    else: E+=[(a,n),(n,b)];n+=1
def brute(n,E):
    N=defaultdict(int)
    def go(i,p,s):
        if i==len(E):
            c=len(set(p))-1;N[(c,s-(n-1-c))]+=1;return
        go(i+1,p,s);a,b=p[E[i][0]],p[E[i][1]];go(i+1,[a if z==b else z for z in p],s+1)
    go(0,list(range(n)),0);return N
N=graph_N(n,E,[1]*len(E));B=brute(n,E);h=snf(laplacian(n,E,[1]*len(E)))
print("(c) vertices",n,"edges",len(E),"invariant factors",h,"N00,N10,N01",N[(0,0)],N[(1,0)],N[(0,1)],"by subsets",B[(0,0)],B[(1,0)],B[(0,1)],"N01 mod 5 =",N[(0,1)]%5)
# (d)
def glue(parts):
    n=1;E=[]
    for k,e in parts:
        f=lambda v:0 if v==0 else n+v-1
        E+=[(f(a),f(b)) for a,b in e];n+=k-1
    return n,E
W=(5,[(1,2),(2,3),(3,4),(4,1)]+[(0,i) for i in (1,2,3,4)]);T=(3,[(0,1),(1,2),(2,0)])
for k in (1,2,3):
    for l in range(4):
        n,E=glue([W]*k+[T]*l);N=graph_N(n,E,[1]*len(E));h=snf(laplacian(n,E,[1]*len(E)))
        d=sum(x%3==0 for x in h);assert d==2*k+l and val(N[(k,0)],3)==val(N[(0,k)],3)==d-2*k
print("(d) k=1,2,3 and l=0..3: v_3(N[k,0])=v_3(N[0,k])=d-2k in all cases")
# (e)
K4=(4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
for name,g in (("K4",K4),("two K4 glued",glue([K4]*2)),("wheel",W)):
    n,E=g;N=graph_N(n,E,[1]*len(E));h=snf(laplacian(n,E,[1]*len(E)))
    print("(e)",name,h,"N10,N01,f1",N[(1,0)],N[(0,1)],N[(1,0)]+N[(0,1)],"N20,N11,N02",N[(2,0)],N[(1,1)],N[(0,2)])
