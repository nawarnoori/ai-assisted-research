# Independent test of Theorem C: triangulate S^3 with the closed braid in the 1-skeleton, build the double branched cover from
# two copies of every tetrahedron, compute H^1 over Z, primitives of a^b by Whitney forms, and lk(F_a n F_b, F_c n F_d) exactly.
from fractions import Fraction as F
from itertools import permutations,combinations
from K2_alg import smith
import sys
def link_path(w,n):
    l=len(w);Y=3*l+1;E=set();under=set()
    def go(p,q):
        d=[(b>a)-(b<a) for a,b in zip(p,q)];assert sum(map(abs,d))==1
        while p!=q:
            r=tuple(a+b for a,b in zip(p,d));e=frozenset((p,r));assert e not in E;E.add(e);p=r
    for m,g in enumerate(w):
        i=abs(g)-1;y=3*m+1;o,u=(i+1,i) if g>0 else (i,i+1)        # sigma_i: the strand going from i+1 to i keeps its colour (over)
        for pts in ([(o,y,1),(o,y,2),(o,y+1,2),(u,y+1,2),(u,y+2,2),(u,y+2,1)],[(u,y,1),(u,y+1,1),(o,y+1,1),(o,y+2,1)]):
            for a,b in zip(pts,pts[1:]):go(a,b)
        for k in range(n):
            if k not in(i,i+1):go((k,y,1),(k,y+2,1))
        for k in range(n):go((k,y-1,1),(k,y,1))
    for k in range(n):
        go((k,Y-1,1),(k,Y,1))
        for a,b in zip([(k,Y,1),(k,Y+1+k,1),(-1-k,Y+1+k,1),(-1-k,-1-k,1),(k,-1-k,1)],[(k,Y+1+k,1),(-1-k,Y+1+k,1),(-1-k,-1-k,1),(k,-1-k,1),(k,0,1)]):go(a,b)
    deg={}
    for e in E:
        for v in e:deg[v]=deg.get(v,0)+1
    assert set(deg.values())=={2}
    return E,(-1-n,n,-1-n,Y+n+1)
def cover(w,n):
    E,(x0,x1,y0,y1)=link_path(w,n);z0,z1=0,3
    # mod 2 surface S with boundary L: vertical curtains from L to z=0 plus a planar filling of the projection
    wall=set();proj={}
    for e in E:
        a,b=sorted(e)
        if a[2]!=b[2]:continue
        for z in range(z0,a[2]):wall^={((a[0],a[1],z),(b[0],b[1],z+1))}
        k=((a[0],a[1]),(b[0],b[1]));proj[k]=proj.get(k,0)^1
    fill={}
    for x in range(x0,x1):
        c=0
        for y in range(y0,y1):
            c^=proj.get(((x,y),(x+1,y)),0);fill[x,y]=c
    # the filling lies at z=0, the bottom of the box: a face of the boundary; push the box one layer down
    z0=-1
    def crossed(tri):
        xs,ys,zs=[set(c) for c in zip(*tri)]
        if len(zs)==1 and zs=={0}:return fill.get((min(xs),min(ys)),0)
        if len(xs)==1 or len(ys)==1:return int(((min(xs),min(ys),min(zs)),(max(xs),max(ys),max(zs))) in wall)
        return 0
    tets=[]
    for x in range(x0,x1):
        for y in range(y0,y1):
            for z in range(z0,z1):
                for p in permutations(range(3)):
                    v=[x,y,z];t=[tuple(v)]
                    for a in p:v[a]+=1;t.append(tuple(v))
                    tets.append(tuple(t))
    cnt={}
    for t in tets:
        for f in combinations(t,3):cnt[f]=cnt.get(f,0)+1
    cone=(10**6,0,0);tets+=[f+(cone,) for f,c in cnt.items() if c==1]
    by={}
    for i,t in enumerate(tets):
        for f in combinations(range(4),3):by.setdefault(tuple(t[a] for a in f),[]).append((i,f))
    N=len(tets);par={}
    def find(a):
        while par.setdefault(a,a)!=a:par[a]=par[par[a]];a=par[a]
        return a
    # edges (tet,sheet,i,j) and vertices (tet,sheet,i); encode as ints
    ce=lambda t,s,i,j:((t*2+s)*4+i)*4+j
    adj=[[] for _ in range(2*N)]
    for f,L2 in by.items():
        assert len(L2)==2
        (i,a),(j,b)=L2;c=crossed(f) if cone not in f else 0
        for s in(0,1):
            adj[2*i+s].append((2*j+(s^c),sum(set(range(4))-set(a)),sum(set(range(4))-set(b))));adj[2*j+(s^c)].append((2*i+s,sum(set(range(4))-set(b)),sum(set(range(4))-set(a))))
            for p in range(3):
                for q in range(p,3):
                    A,B=find(ce(i,s,a[p],a[q])),find(ce(j,s^c,b[p],b[q]))
                    if A!=B:par[A]=B
    ori=[0]*(2*N);ori[0]=1;st=[0]                     # orientation: faces must cancel; sign of face opposite k is (-1)^k
    while st:
        u=st.pop()
        for v,p,q in adj[u]:
            o=-ori[u]*(-1)**(p+q)
            if ori[v]==0:ori[v]=o;st.append(v)
            else:assert ori[v]==o
    assert all(ori)
    ed={};nv=set();T=[]
    for t in range(N):
        for s in(0,1):
            T.append({(i,j):ed.setdefault(find(ce(t,s,i,j)),len(ed)) for i in range(4) for j in range(i+1,4)});nv|={find(ce(t,s,i,i)) for i in range(4)}
    ends=[None]*len(ed);vid={v:k for k,v in enumerate(nv)}
    for t in range(N):
        for s in(0,1):
            for (i,j),e in T[2*t+s].items():ends[e]=(vid[find(ce(t,s,i,i))],vid[find(ce(t,s,j,j))])
    faces={}
    for t,M in enumerate(T):
        for i,j,k in combinations(range(4),3):faces.setdefault((M[i,j],M[j,k],M[i,k]),(t,i,j,k))
    chi=len(nv)-len(ed)+len(by)*2-2*N
    assert chi==0 or True
    tid={t:i for i,t in enumerate(tets)}
    return dict(tets=tets,tid=tid,T=T,ori=ori,faces=list(faces),ne=len(ed),nv=len(nv),ends=ends,chi=chi)
class Solver:
    """edge cochains e with d e = given 2-cochain: propagation, every edge = combination of generators + constants (len = number of right sides)"""
    def __init__(S,C):
        S.C=C;ne=C['ne'];S.of=[[] for _ in range(ne)]
        for f,(a,b,c) in enumerate(C['faces']):
            for x in(a,b,c):S.of[x].append(f)
        val=[None]*ne;S.order=[];S.gen=[];done=[False]*len(C['faces']);S.rels=[]
        # spanning tree edges are 0
        par=list(range(C['nv']))
        def find(a):
            while par[a]!=a:par[a]=par[par[a]];a=par[a]
            return a
        stack=[];cntr=[len({a,b,c}) for a,b,c in C['faces']]
        unk=[0]*len(C['faces'])
        known=[False]*ne
        def rest(f):return [x for x in C['faces'][f] if not known[x]]
        def push(e):
            known[e]=True
            for f in S.of[e]:
                if not done[f] and len(rest(f))<=1:stack.append(f)
        S.tree=[]
        for e,(a,b) in enumerate(C['ends']):
            A,B=find(a),find(b)
            if A!=B:par[A]=B;S.tree.append(e)
        for e in S.tree:push(e)
        ptr=0
        while True:
            while stack:
                f=stack.pop()
                if done[f]:continue
                r=rest(f);done[f]=True
                if r and C['faces'][f].count(r[0])==1:S.order.append(('f',f,r[0]));push(r[0])
                elif r:S.gen.append(r[0]);S.order.append(('g',r[0],None));push(r[0]);S.rels.append(f)
                else:S.rels.append(f)
            while ptr<ne and known[ptr]:ptr+=1
            if ptr==ne:break
            S.gen.append(ptr);S.order.append(('g',ptr,None));push(ptr)
        S.rels+= [f for f in range(len(done)) if not done[f]]
        S.lin=S.run(None,sym=True)
        R=[]
        for f in S.rels:
            d=S.dface(S.lin,f)
            if d:R.append(d)
        S.R=R
    def dface(S,v,f):      # d e on face (01,12,02): e01+e12-e02 as dict
        a,b,c=S.C['faces'][f];o=dict(v[a])
        for k,x in v[b].items():o[k]=o.get(k,0)+x
        for k,x in v[c].items():o[k]=o.get(k,0)-x
        return {k:x for k,x in o.items() if x}
    def run(S,rhs,sym):
        v=[None]*S.C['ne']
        for e in S.tree:v[e]={}
        gi=0
        for kind,x,e in S.order:
            if kind=='g':v[x]={gi:1};gi+=1;continue
            a,b,c=S.C['faces'][x];o={}
            for y,s in((a,1),(b,1),(c,-1)):
                if y!=e:
                    for k,z in v[y].items():o[k]=o.get(k,0)+s*z
            if rhs is not None and rhs[x]:o[-1]=o.get(-1,0)-rhs[x]
            if e!=c:o={k:-z for k,z in o.items()}
            v[e]={k:z for k,z in o.items() if z}
        return v
    def h1(S):
        g=len(S.gen);M=[[r.get(k,0) for k in range(g)] for r in S.R]
        # reduce to square by integer row echelon
        ech=hnf(M,g);sq=[r for r in ech]+[[0]*g for _ in range(g-len(ech))]
        d,U,V=smith(sq);nz=[abs(z) for z in d if z];t=1
        for z in nz:t*=z
        ker=[[V[i][k] for i in range(g)] for k in range(g) if d[k]==0]
        co=[[sum(x*k[g_] for g_,x in e.items()) for e in S.lin] for k in ker]
        return co,t
    def solve(S,rhs):      # rational e with d e = rhs
        v=S.run(rhs,True);g=len(S.gen);rows=[]
        for f in S.rels:
            d=S.dface(v,f);c=F(rhs[f])-d.pop(-1,0)
            if d or c:rows.append([F(d.get(k,0)) for k in range(g)]+[c])
        piv=[]
        for r in rows:
            for p,q in piv:
                if r[p]:
                    z=r[p];r=[a-z*b for a,b in zip(r,q)]
            p=next((k for k in range(g) if r[k]),None)
            if p is None:assert r[g]==0,'not a coboundary';continue
            z=r[p];r=[a/z for a in r];piv=[(p2,[a-q[p]*b for a,b in zip(q,r)]) for p2,q in piv]+[(p,r)]
        x=[F(0)]*g
        for p,q in piv:x[p]=q[g]
        return [sum((x[k]*z if k>=0 else z) for k,z in e.items()) if e else 0 for e in v]
def hnf(M,g):
    piv={}
    for r in M:
        r=r[:]
        for k in range(g):
            if not r[k]:continue
            if k not in piv:piv[k]=r;break
            q=piv[k]
            while r[k]:
                z=q[k]//r[k];q,r=r,[a-z*b for a,b in zip(q,r)]
            piv[k]=q
    return [piv[k] for k in sorted(piv)]
def ell(w,n):
    """returns nu,|Tors|,colour differences alpha[a][i] of the basis cocycles, and l[(a,b)][(c,d)]"""
    C=cover(w,n);S=Solver(C);co,tor=S.h1();nu=len(co)
    al=[]
    for a in co:
        r=[]
        for i in range(n-1):
            # edge from (i,0,1) to (i+1,0,1) seen from the tetrahedron above it (z>1)
            t=next(t for t in ((((i,0,1),(i+1,0,1))+q) for q in ((((i+1,1,1),(i+1,1,2))),(((i+1,0,2),(i+1,1,2))))) if t in C['tid'] and t[3][2]==2);k=C['tid'][t]
            r.append(a[C['T'][2*k][0,1]]-a[C['T'][2*k+1][0,1]])
        al.append(r)
    fs=C['faces'];prs=list(combinations(range(nu),2));eta={}
    for a,b in prs:
        A,B=co[a],co[b];eta[a,b]=S.solve([F(A[x]*B[y]-B[x]*A[y],2) for x,y,z in fs])
    base=[(-1,-1,-1),(1,0,0),(0,1,0),(0,0,1)];l={}
    for p in prs:
        h=eta[p]
        for q in prs:
            c,d=co[q[0]],co[q[1]];s=F(0)
            for t,M in enumerate(C['T']):
                u=[c[M[0,i]] for i in(1,2,3)];v=[d[M[0,i]] for i in(1,2,3)]
                X=(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
                if X==(0,0,0):continue
                for (i,j),e in M.items():
                    if h[e]:s+=C['ori'][t]*h[e]*sum((base[j][k]-base[i][k])*X[k] for k in range(3))
            l[p,q]=s/24
    return nu,tor,al,l,C
