"""Explicit braids for the ring links M_j (j=3,4,5; n=2j+1 strands).
For each v find a braid g with g(W_{[1..5]}) = P_v+P_{v+1} modulo 3, by a search from both ends
(states: the bivector of the subspace modulo 3). Then the braid prod g_v c g_v^{-1} is given to X1_words."""
import numpy as np,subprocess,os,sys
HERE=os.path.dirname(os.path.abspath(__file__))
def w(n,i): v=np.zeros(n,int); v[i-1]=v[i]=1; return v
def biv(ps):
    M=0
    for a,b in ps: M=M+np.outer(a,b)-np.outer(b,a)
    return (M%3).astype(np.int8)
def act(S,g):       # S: (N,n,n); b_g M b_g^T
    i=abs(g)-1; S=S.copy()
    for ax in (1,2):
        A=np.take(S,i,axis=ax).astype(np.int16); B=np.take(S,i+1,axis=ax).astype(np.int16)
        if g>0: A2,B2=(2*A-B)%3,A
        else: A2,B2=B,(2*B-A)%3
        if ax==1: S[:,i,:]=A2; S[:,i+1,:]=B2
        else: S[:,:,i]=A2; S[:,:,i+1]=B2
    return S
def keys(S):
    n=S.shape[1]; iu=np.triu_indices(n,1); F=S[:,iu[0],iu[1]].astype(np.uint64); k=F.shape[1]; h=min(k,40)
    p=np.uint64(3)**np.arange(40,dtype=np.uint64)
    a=(F[:,:h]*p[:h]).sum(1); b=(F[:,h:]*p[:k-h]).sum(1) if k>h else np.zeros(len(F),np.uint64)
    r=np.empty(len(F),dtype=[('a','u8'),('b','u8')]); r['a']=a; r['b']=b; return r
class Side:
    def __init__(s,M): s.lv=[(M,None,None)]; s.k=keys(M); s.seen=np.sort(s.k); s.kl=[s.k]
    def grow(s,gens):
        S=s.lv[-1][0]; X=[];P=[];G=[]
        for g in gens: X.append(act(S,g)); P.append(np.arange(len(S))); G.append(np.full(len(S),g))
        X=np.concatenate(X);P=np.concatenate(P);G=np.concatenate(G);k=keys(X)
        _,u=np.unique(k,return_index=True); u=u[~np.isin(k[u],s.seen)]
        s.lv.append((X[u],P[u],G[u])); s.kl.append(k[u]); s.seen=np.sort(np.concatenate([s.seen,k[u]]))
    def path(s,l,i):
        r=[]
        while l>0: _,P,G=s.lv[l]; r.append(int(G[i])); i=P[i]; l-=1
        return r,int(i)   # last applied first, and the index of the root
def find(A,B,gens):
    a,b=Side(A),Side(B[None])
    while True:
        c,ia,ib=np.intersect1d(a.kl[-1],b.kl[-1],return_indices=True)
        if len(c):
            pa,root=a.path(len(a.lv)-1,ia[0])    # reversed: applied to A in this order
            pb,_=b.path(len(b.lv)-1,ib[0])       # last applied first; undo in this order
            return root,pa[::-1]+[-g for g in pb]
        (a if len(a.kl[-1])<=len(b.kl[-1]) else b).grow(gens)
for j in map(int,sys.argv[1:]):
    n=2*j+1; P=[]
    for v in range(j):
        a=sum(w(n,2*i+1) for i in range(v+1)); P.append((a,w(n,2*v+2)))
    gens=[s*i for i in range(1,n) for s in (1,-1)]
    order=list(range(0,j,2))+list(range(1,j,2))[::-1]   # zigzag order of the planes around the ring
    P=[P[i] for i in order]
    start=np.stack([biv([(w(n,l+1),w(n,l+2)),(w(n,l+1)+w(n,l+3),w(n,l+4))]) for l in range(n-4)]); word=[]; L=[]
    for v in range(j):
        T=biv([P[v],P[(v+1)%j]]); root,g=find(start,T,gens); L.append((root+1,g)); c=[root+i for _ in range(10) for i in (1,2,3,4)]
        X=start[root:root+1]
        for x in g: X=act(X,x)
        assert (X[0]==T).all()
        word+= [-x for x in reversed(g)]+c+g    # first letter acts first
    r=subprocess.run([HERE+"/X1_words"],input="%d %d %s\n"%(n,len(word),' '.join(map(str,word))),capture_output=True,text=True).stdout.split()
    v3=lambda a:99 if a==0 else next(k for k in range(99) if a%3**(k+1))
    vals=[v3(int(a)) for a in r]
    print("j=%d d=%d strands=%d crossings=%d (first strand of the window, conjugator)=%s"%(j,2*j,n,len(word),L)); print("  c_0.. mod 3^10:",r); print("  valuations:",vals," level",min(2*v+i for i,v in enumerate(vals)),flush=True)
    open(HERE+"/X1_ring_%d.word"%j,"w").write("%d %d %s\n"%(n,len(word),' '.join(map(str,word))))
