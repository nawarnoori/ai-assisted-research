"""As U8_operators.py, but only sweeps of graphs with at least 4 vertices (new vertices and edges are preferred).
Checks for the braid-free proof of Theorem 4: (1) the four relations between cups and caps on the exterior algebra;
(2) random sweeps: matrix element against the graph sum, the determinant formula, the group, over a prime field and over Z."""
import sys,random
from collections import defaultdict
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)));sys.dont_write_bytecode=True
from U1_lib import *
P=(1<<61)-1;random.seed(6);inv=lambda z:pow(z,-1,P)
# vectors of the exterior algebra: dict bitmask -> coefficient, bit k-1 for e_k
def add(d,k,c):
    c=(d.get(k,0)+c)%P
    if c:d[k]=c
    else:d.pop(k,None)
def cup(v,p,n,t):   # sigma: e_k -> e_k (k<p), rho e_{k+2} (k>=p), rho=-t; then (e_p+e_{p+1}) wedge
    o={}
    for S,c in v.items():
        lo=S&((1<<(p-1))-1);hi=S>>(p-1);T=lo|(hi<<(p+1));c=c*pow(-t,bin(hi).count("1"),P)*(-1)**bin(lo).count("1")%P
        add(o,T|1<<(p-1),c);add(o,T|1<<p,c)
    return o
def cap(v,q,n,t):   # contraction with t e_q* + e_{q+1}*, then e_q,e_{q+1}->0, e_k -> rho^-1 e_{k-2} (k>q+1)
    o={};r=inv(-t%P)
    for S,c in v.items():
        a=S>>(q-1)&3
        if a in(0,3):continue
        lo=S&((1<<(q-1))-1);hi=S>>(q+1)
        c=c*(t if a==1 else 1)*(-1)**bin(lo).count("1")*pow(r,bin(hi).count("1"),P)%P
        add(o,lo|hi<<(q-1),c)
    return o
def lin(v,u,g):
    o=dict(v)
    for k,c in u.items(): add(o,k,g*c)
    return o
sc=lambda v,g:{k:c*g%P for k,c in v.items() if c*g%P}
cnt=0
for n in range(1,6):
    for S in range(1<<n):
        t=random.randrange(2,P);v={S:1}
        for p in range(1,n+2):
            u=cup(v,p,n,t)
            for q in range(1,n+2):
                x=cap(u,q,n+2,t)
                if q==p: y=sc(v,1+t)
                elif q==p+1: y=sc(v,t)
                elif q==p-1: y=v
                elif q>p+1: y=sc(cup(cap(v,q-2,n,t),p,n-2,t),t)
                else: y=sc(cup(cap(v,q,n,t),p-2,n-2,t),inv(t))
                assert x==y,(n,S,p,q);cnt+=1
print("(1) relations checked:",cnt)
def sweep():
    """random word: ('C',p) cup, ('B',q) cap, ('E',p) edge in the odd gap p; starts and ends with one strand"""
    W=[];n=1;L=random.randint(14,30)
    while len(W)<L or n>1:
        ch=[]
        if len(W)<L and n<9: ch+=['C']*3
        if n>=3: ch+=['B']*(2 if len(W)<L else 4)+['E']*(4 if len(W)<L+6 else 1)
        k=random.choice(ch or ['C'])
        if k=='C':p=random.choice(range(2,n+2,2)) if random.random()<.8 else random.randint(1,n+1);W.append((k,p));n+=2
        elif k=='B':p=random.randint(1,n-1);W.append((k,p));n-=2
        else: p=random.choice(range(1,n,2));W.append((k,p))
    return W
def graph(W):
    """vertices = connected even gaps (gap 0 is vertex 0). Returns None unless the drawing is a disc for each vertex and connected."""
    par=[0];cyc=0
    def f(a):
        while par[a]!=a:a=par[a]
        return a
    g=[0,None];E=[]      # gap labels: vertex names in even gaps, None in odd gaps
    for k,p in W:
        if k=='C':
            if p%2: g[p:p]=[None,g[p-1]]        # new face gap p inside the vertex gap p-1
            else: par.append(len(par));g[p:p]=[len(par)-1,None]
        elif k=='B':
            if p%2:                              # face gap closes, vertices p-1, p+1 merge
                a,b=f(g[p-1]),f(g[p+1])
                if a==b: cyc+=1
                else: par[max(a,b)]=min(a,b)
                del g[p:p+2]
            else: del g[p:p+2]
        else: E.append((g[p-1],g[p+1]))
    if cyc: return None
    names={};E=[(f(a),f(b)) for a,b in E]
    for a in range(len(par)): names.setdefault(f(a),len(names))
    E=[(names[a],names[b]) for a,b in E];n=len(names);comp=list(range(n))
    for a,b in E: comp=[comp[a] if z==comp[b] else z for z in comp]
    return (n,E) if len(set(comp))==1 else None
def det(M):
    M=[r[:] for r in M];d=1
    for i in range(len(M)):
        j=next((j for j in range(i,len(M)) if M[j][i]%P),None)
        if j is None:return 0
        if j!=i:M[i],M[j]=M[j],M[i];d=-d
        d=d*M[i][i]%P;iv=inv(M[i][i])
        for k in range(i+1,len(M)):
            f=M[k][i]*iv%P
            if f:M[k]=[(x-f*y)%P for x,y in zip(M[k],M[i])]
    return d%P
def matrixM(W,w,t,mod,kill=()):
    """M[a][b]=phi_a(transport of w_b); kill: {edge index: set Z} inserts eps_Z before the edge map"""
    rho=-t;ri=inv(rho%P) if mod else (1 if rho==1 else None)
    cols=[];rows=[];e=0
    for k,p in W:
        if k=='C': cols=[c[:p-1]+[0,0]+[rho*z for z in c[p-1:]] for c in cols]+[None];n=(len(cols[0]) if len(cols)>1 else cur+2);cur=n;cols[-1]=[int(i in(p-1,p)) for i in range(n)]
        elif k=='B':
            rows.append([t*c[p-1]+c[p] for c in cols]);cols=[c[:p-1]+[ri*z for z in c[p+1:]] for c in cols];cur-=2
        else:
            for c in cols:
                for z in dict(kill).get(e,()): c[p-1+z]=0
                D=w[e]*(t*c[p-1]+c[p]);c[p-1]+=D;c[p]+=D
            e+=1
        if mod: cols=[[z%P for z in c] for c in cols]
        if not W: pass
    m=len(rows);return [r+[0]*(m-len(r)) for r in rows]
def wrapM(*a,**k):
    global cur;cur=1
    return _m(*a,**k)
import types
src=__import__("inspect").getsource(matrixM).replace("def matrixM(W,w,t,mod,kill=()):","def _m(W,w,t,mod,kill=()):\n    global cur")
exec(src)
good=tries=0;sizes=defaultdict(int);nt=lambda h:[x for x in h if x!=1]
while good<600:
    tries+=1;W=sweep();G=graph(W)
    if G is None: continue
    n,E=G
    if n<4: continue
    r=n-1;t=random.randrange(2,P);x=t+1;w=[random.choice([0,random.randrange(P)]) if random.random()<.2 else random.randrange(P) for _ in E]
    v={0:1};s=1;e=0
    for k,p in W:
        if k=='C': v=cup(v,p,s,t);s+=2
        elif k=='B': v=cap(v,p,s,t);s-=2
        else: v=lin(v,cup(cap(v,p,s,t),p,s-2,t),w[e]);e+=1
    e0=sum((q+1)//2 for k,q in W if k=='B')-sum(q//2 for k,q in W if k=='C')
    F=0
    for (c,m),z in (graph_N(n,E,w) if E else {(0,0):1}).items(): F+=z*pow(inv(t),c,P)*pow(x,c+m,P)
    pt=lambda k:pow(t,k,P) if k>=0 else pow(inv(t),-k,P)
    assert set(v)<={0} and v.get(0,0)==pt(e0+r)*F%P,(W,E)
    # determinant expansion: sum over sets of edges, each with coefficient -x y (1 - eps_p - eps_{p+1} + eps_{p,p+1}), y=w/(1+wx)
    if len(E)<=3 or (len(E)<=5 and good%5==0):
        tot=0;ty=[]
        for z in w:
            y=-x*z*inv((1+z*x)%P)%P;ty.append([((),(1+y)%P),((0,),-y%P),((1,),-y%P),((0,1),y)])
        def go(i,kill,c):
            global tot
            if i==len(E): tot=(tot+c*det(wrapM(W,w,t,True,kill)))%P;return
            for Z,co in ty[i]: go(i+1,kill+[(i,Z)],c*co%P)
        go(0,[],1);sg=v.get(0,0)
        seq=[k for k,_ in W if k!='E'];cb=0;tn=0
        # sign: (-1)^(sum over cups of the number of caps before it) times the sign of the row expansion
        for k in seq:
            if k=='B':cb+=1
            else:tn+=cb
        assert tot in(sg,-sg%P);sizes["determinant formula"]+=1;mu=seq.count("C");sizes["sign as predicted"]+=(tot*(-1)**(tn+mu*(mu-1)//2)-sg)%P==0
    wi=[random.randint(-4,4) for _ in E]
    M0=wrapM(W,wi,-1,False)
    assert nt(snf(M0))==nt(snf(laplacian(n,E,wi)));sizes["edges>=5"]+=len(E)>=5;sizes["vertices>=4"]+=n>=4
    good+=1
print("(2) random sweeps checked:",good,"of",tries,"drawn;",dict(sizes))
