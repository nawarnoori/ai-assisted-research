"""Rank generating function N[c,m] = sum of w^A over edge sets A with corank c and nullity m,
the reduced weighted Laplacian, and products of invariant factors. All exact integers."""
from collections import defaultdict
from math import gcd
def graph_N(n, edges, w):
    """Transfer over edges; vertices are forgotten after their last edge. The graph must be connected."""
    last={}
    first={}
    for i,(a,b) in enumerate(edges):
        for z in (a,b):
            last[z]=i; first.setdefault(z,i)
    # state: tuple of (vertex,label) for live vertices; value: dict (closed components, nullity)->int
    st={():{(0,0):1}}
    for i,(a,b) in enumerate(edges):
        new=defaultdict(lambda: defaultdict(int))
        for s,poly in st.items():
            d=dict(s)
            for z in (a,b):
                if first[z]==i and z not in d: d[z]=z+1000
            for use in (0,1):
                e=dict(d); dn=0; f=1
                if use:
                    f=w[i]
                    if f==0: continue
                    if e[a]==e[b]: dn=1
                    else:
                        x,y=e[a],e[b]
                        for z in e:
                            if e[z]==y: e[z]=x
                dc=0
                for z in set((a,b)):
                    if last[z]==i:
                        l=e.pop(z)
                        if l not in e.values(): dc+=1
                lab={}; key=[]
                for z in sorted(e):
                    key.append((z,lab.setdefault(e[z],len(lab))))
                t=new[tuple(key)]
                for (c,m),v in poly.items(): t[(c+dc,m+dn)]+=v*f
        st=new
    out=defaultdict(int)
    for s,poly in st.items():
        for (c,m),v in poly.items(): out[(c-1,m)]+=v
    return out
def laplacian(n,edges,w):
    L=[[0]*n for _ in range(n)]
    for (a,b),x in zip(edges,w):
        if a!=b:
            L[a][a]+=x;L[b][b]+=x;L[a][b]-=x;L[b][a]-=x
    return [r[1:] for r in L[1:]]
def snf(M):
    """Invariant factors h_1 | ... | h_r of a square integer matrix (zeros last)."""
    M=[r[:] for r in M]; out=[]; r=len(M)
    while M and M[0]:
        best=None
        for i,row in enumerate(M):
            for j,x in enumerate(row):
                if x and (best is None or abs(x)<best[0]): best=(abs(x),i,j)
        if best is None: break
        _,i,j=best
        M[0],M[i]=M[i],M[0]
        for row in M: row[0],row[j]=row[j],row[0]
        while True:
            p=M[0][0]; ok=True
            for i in range(1,len(M)):
                q=M[i][0]//p
                if q: M[i]=[x-q*y for x,y in zip(M[i],M[0])]
                if M[i][0]:
                    M[0],M[i]=M[i],M[0]; ok=False;break
            if not ok: continue
            for j in range(1,len(M[0])):
                q=M[0][j]//p
                if q:
                    for row in M: row[j]-=q*row[0]
                if M[0][j]:
                    for row in M: row[0],row[j]=row[j],row[0]
                    ok=False;break
            if not ok: continue
            bad=[i for i in range(1,len(M)) if any(x%p for x in M[i])]
            if bad:
                M[0]=[x+y for x,y in zip(M[0],M[bad[0]])]; continue
            break
        out.append(abs(M[0][0]))
        M=[row[1:] for row in M[1:]]
    return out+[0]*(r-len(out))
def fitt(h,k):
    p=1
    for x in h[:max(0,len(h)-k)]: p*=x
    return p
def divides(g,x): return x==0 if g==0 else x%g==0
def matroid_N(D,w):
    """D: r x E integer matrix of rank r (list of rows); rank over Q mod a big prime."""
    P=1000003; r=len(D); E=len(D[0]); out=defaultdict(int)
    cols=[[D[i][e]%P for i in range(r)] for e in range(E)]
    def red(basis,v):
        v=v[:]
        for p,b in basis:
            if v[p]:
                f=v[p]; v=[(x-f*y)%P for x,y in zip(v,b)]
        for p in range(r):
            if v[p]:
                iv=pow(v[p],-1,P); return (p,[x*iv%P for x in v])
        return None
    def go(e,basis,m,val):
        if e==E: out[(r-len(basis),m)]+=val; return
        go(e+1,basis,m,val)
        if w[e]==0: return
        x=red(basis,cols[e])
        if x is None: go(e+1,basis,m+1,val*w[e])
        else: go(e+1,basis+[x],m,val*w[e])
    go(0,[],0,1)
    return out
def gram(D,w):
    r=len(D);E=len(w)
    return [[sum(D[i][e]*w[e]*D[j][e] for e in range(E)) for j in range(r)] for i in range(r)]
