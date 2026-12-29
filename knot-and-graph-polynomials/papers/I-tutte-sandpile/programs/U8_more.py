"""(1) Theorem 4 with weights in F_p[y] (y-adic valuations); (2) the identities for a triangle-star exchange in two variables;
(3) the refined statement at the prime 2 for non-planar graphs of type K5 and K33; (4) the prime 3, signed sums."""
import sys,random
from collections import defaultdict
from math import comb
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)));sys.dont_write_bytecode=True
from U1_lib import *
from U1_planar import make
from U1_first import K,KB
random.seed(12);T=14
class S:            # power series in y over F_p, truncated at y^T
    __slots__=("a","p")
    def __init__(s,a,p): s.a=(list(a)+[0]*T)[:T];s.p=p
    def __add__(s,o):
        if not isinstance(o,S): o=S([o],s.p)
        return S([(x+y)%s.p for x,y in zip(s.a,o.a)],s.p)
    __radd__=__add__
    def __neg__(s): return S([-x%s.p for x in s.a],s.p)
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o):
        if not isinstance(o,S): return S([x*o%s.p for x in s.a],s.p)
        r=[0]*T
        for i,x in enumerate(s.a):
            if x:
                for j in range(T-i): r[i+j]+=x*o.a[j]
        return S([z%s.p for z in r],s.p)
    __rmul__=__mul__
    def __eq__(s,o): return all(x==0 for x in s.a) if o==0 else s is o
    def val(s): return next((i for i,x in enumerate(s.a) if x),T)
    def shift(s,k): return S(s.a[k:],s.p)
    def inv(s):
        i=pow(s.a[0],-1,s.p);r=[i]
        for k in range(1,T): r.append(-i*sum(s.a[j]*r[k-j] for j in range(1,k+1))%s.p)
        return S(r,s.p)
def vals(M):        # y-adic valuations of the invariant factors, by elimination with a pivot of least valuation
    out=[]
    while M:
        v,i,j=min((x.val(),i,j) for i,r in enumerate(M) for j,x in enumerate(r))
        if v==T: return out+[T]*len(M)
        out.append(v);M[0],M[i]=M[i],M[0]
        for r in M:r[0],r[j]=r[j],r[0]
        u=M[0][0].shift(v).inv();N=[]
        for r in M[1:]:
            f=r[0].shift(v)*u;N.append([x-f*z for x,z in zip(r[1:],M[0][1:])])
        M=N
    return out
c1=defaultdict(int)
while c1["graphs"]<1500:
    n,E=make()
    if len(E)>16: continue
    p=random.choice([2,3,5]);w=[]
    for _ in E:
        q=random.random();lo=0 if q<.6 else 1 if q<.85 else 2
        w.append(S([0]*lo+[random.randrange(1,p)]+[random.randrange(p) for _ in range(3)],p) if q<.97 else S([0],p))
    L=[[S([0],p) for _ in range(n)] for _ in range(n)]
    for (a,b),z in zip(E,w):
        if a!=b: L[a][a]+=z;L[b][b]+=z;L[a][b]-=z;L[b][a]-=z
    h=vals([r[1:] for r in L[1:]])
    if max(h,default=0)>=5: continue       # keep the truncation harmless
    fit=lambda k:sum(h[:max(0,len(h)-k)])
    if fit(2)==0: continue
    c1["graphs"]+=1;c1["Fitt_4 not 1"]+=fit(4)>0
    for (c,m),z in graph_N(n,E,w).items():
        if isinstance(z,S) and z.val()<min(T,fit(2*(c+m))): c1["failures"]+=1
print("(1) weights in F_p[y]:",dict(c1),"failures:",c1["failures"])
P=(1<<61)-1
def R(n,E,u,v): return sum(z*pow(u,c,P)*pow(v,m,P) for (c,m),z in graph_N(n,E,[1]*len(E)).items())%P if E else 1
ok=0
while ok<300:
    n=random.randint(3,6);E=[(i,random.randrange(i)) for i in range(1,n)]+[(random.randrange(n),random.randrange(n)) for _ in range(random.randint(0,5))]
    u,v=random.randrange(P),random.randrange(P);C=D=H=0
    def go(i,p,q):
        global C,D,H
        if i==len(E):
            c=len(set(p))-1;m=q-(n-1-c);k=len({p[0],p[1],p[2]})
            if k==1:C+=pow(u,c,P)*pow(v,m,P)
            elif k==3:D+=pow(u,c-2,P)*pow(v,m,P)
            else:H+=pow(u,c-1,P)*pow(v,m,P)
            return
        go(i+1,p,q);a,b=p[E[i][0]],p[E[i][1]];go(i+1,[a if z==b else z for z in p],q+1)
    go(0,list(range(n)),0)
    tri=[(1,2),(0,2),(0,1)];con=lambda I:[tuple(min(I) if z in I else z for z in e) for e in E]
    def ren(F):
        V=sorted({z for e in F for z in e}|{0});return len(V),[(V.index(a),V.index(b)) for a,b in F]
    chk=[(R(n,E+tri,u,v),C*(1+v)**3+D*(u*u+3*u+3+v)+H*(1+v)*(u+v+2)),
         (R(n+1,E+[(0,n),(1,n),(2,n)],u,v),C*(v*v+3*v+3+u)+D*(1+u)**3+H*(1+u)*(u+v+2)),
         (R(n,E,u,v),C+u*u*D+u*H),(R(*ren(con({0,1,2})),u,v),v*v*C+D+v*H),
         (sum(R(*ren(con(I)),u,v) for I in({0,1},{0,2},{1,2})),3*v*C+3*u*D+(u*v+2)*H)]
    assert all((a-b)%P==0 for a,b in chk);ok+=1
print("(2) exchange identities checked:",ok)
def vp(x,p):
    if x==0:return 99
    k=0
    while x%p==0:x//=p;k+=1
    return k
c3=defaultdict(int)
for _ in range(6000):
    n,E0=random.choice([K(5),KB(3,3)]);E=[]
    for a,b in E0:
        z=random.choice([1,2,2,2,3,-2,-2])
        if z>0:E+=[(a,b)]*z
        else:E+=[(a,n),(n,b)];n+=1
    if len(E)>24: continue
    h=snf(laplacian(n,E,[1]*len(E)));d=sum(x%2==0 for x in h)
    if d<3: continue
    N=graph_N(n,E,[1]*len(E));c3["graphs, d>=3"]+=1;c3["d>=5"]+=d>=5
    c3["failures"]+=any(vp(sum(comb(m,i)*N[(k-m,m)] for m in range(k+1)),2)<d-k-i for k in range(d+1) for i in range(k+1))
    c3["failures with full powers"]+=any(not divides(fitt(h,2*k)<<(k-i),sum(comb(m,i)*N[(k-m,m)] for m in range(k+1))) for k in range(d//2+1) for i in range(k+1))
print("(3) K5 and K33 types at the prime 2:",dict(c3))
le={};cnt=0
while cnt<900:
    n,E=make()
    if len(E)>26: continue
    h=snf(laplacian(n,E,[1]*len(E)));d=sum(x%3==0 for x in h)
    if d<2: continue
    N=graph_N(n,E,[1]*len(E));cnt+=1
    for k in range(1,d//2+1):
        for i in range(k+1):
            s=sum((-1)**(k-m)*comb(m,i)*N[(k-m,m)] for m in range(k+1));q=(k,i);le[q]=min(le.get(q,99),vp(s,3)-(d-2*k))
print("(4) p=3, planar, least v_3 of sum (-1)^c C(m,i) N[c,m] minus (d-2k), by (k,i):",le)
