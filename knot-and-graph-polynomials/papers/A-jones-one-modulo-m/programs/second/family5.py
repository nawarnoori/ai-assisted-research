"""Checks of the knots G_1, G_2, G_3 of Theorem C from their diagrams (Section 14).

Written by the second reader of version f (an AI agent, R22). Changed for this folder: the file paths, the names of the entries, and a
fixed seed for the random points. The diagrams are those of outputs/version-f/glued.json. Run in the SageMath image, from the folder of the paper:
    sage -python programs/second/family5.py 2,3,4,5 [REGINA_FOLDER] > programs/second/family5_output.txt
1. Regina simplifies the diagram after changing c2, c3 or both; no crossing left means the unknot.
2. The Alexander polynomial at three random points modulo the prime 2^61 - 1. If it is 1, the determinant is +-t^k with the same sign and
   the same k at all three points. This is evidence and not a proof. large_knot.py computes the polynomial of G_1 for m = 5 exactly.
"""
import sys,json,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'code/version-f'),sys.argv[2] if len(sys.argv)>2 else str(ROOT/'pylib')]; import regina
from diagrams import from_pd,to_pd,change
gl=json.loads((ROOT/'outputs/version-f/glued.json').read_text()); random.seed(22)
def link(X): return regina.Link.fromPD([tuple(q+1 for q in p) for p in to_pd(X)])
def unknot(X):
    L=link(X); m=L.size()
    for _ in range(60):
        L.simplify(); m=min(m,L.size())
        if L.size()==0: return 'unknot (0 crossings)'
    return 'not decided, smallest %d'%m
q=2**61-1
def alex(D,T):
    """Determinant modulo the prime q of the Alexander matrix at t=T, one row and column removed."""
    n=len(D); par=list(range(2*n))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for e,bl,br,tl,tr in D:
        a,b=(bl,tr) if e>0 else (br,tl)   # over strand: which one goes up right
        par[f(a)]=f(b)
    arcs={r:i for i,r in enumerate(sorted({f(x) for x in range(2*n)}))}; assert len(arcs)==n
    M=[]
    for e,bl,br,tl,tr in D:
        o,ui,uo=(bl,br,tl) if e>0 else (br,bl,tr)
        r={}
        for x,c in ((o,1-T),(ui,T if e>0 else -1),(uo,-1 if e>0 else T)): k=arcs[f(x)]; r[k]=(r.get(k,0)+c)%q
        M.append(r)
    A=[[r.get(j,0) for j in range(n-1)] for r in M[:-1]]; d=1; m=n-1
    for c in range(m):
        p=next((r for r in range(c,m) if A[r][c]),None)
        if p is None: return 0
        if p!=c: A[p],A[c]=A[c],A[p]; d=-d
        d=d*A[c][c]%q; iv=pow(A[c][c],-1,q); R=A[c]
        for r in range(c+1,m):
            if A[r][c]:
                k=A[r][c]*iv%q; Z=A[r]
                for j in range(c,m):
                    if R[j]: Z[j]=(Z[j]-k*R[j])%q
    return d%q
def unit(D):
    """Returns (sign, power) if the value is the same +-T^k at three random T, else None."""
    c=None
    for _ in range(3):
        T=random.randrange(2,q); v=alex(D,T); s={(sg,k) for sg in (1,-1) for k in range(-len(D),len(D)+1) if v==sg*pow(T,k,q)%q}
        c=s if c is None else c&s
    return c
print('test on 17nh_1956596, whose Alexander polynomial is not 1; (sign,k):',unit(from_pd(json.loads((ROOT/'outputs/version-f/codes.json').read_text())['17nh_1956596'])))
for m in sys.argv[1].split(','):
    for n in (1,2,3):
        x=gl['G_%d for %s'%(n,m)]; G=from_pd(x['pd']); print('m',m,'G%d'%n,len(G),'crossings; Alexander polynomial +-t^k, (sign,k):',unit(G),flush=True)
        for s in ([x['c2']],[x['c3']],[x['c2'],x['c3']]): print('   change',s,unknot(change(G,s)),flush=True)
