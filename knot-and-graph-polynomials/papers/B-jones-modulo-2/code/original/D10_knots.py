"""Referee's test of the theorem in D8 with own diagrams and with Regina's Jones polynomial.
Targets are chosen first (coset representative printed by Aiello-Baader-Ferretti plus f*g); the
theorem is then used to name a knot; Regina computes V from the PD code; the whole set of
exponents modulo 2 is compared, with no shift allowed.  The writhe is also computed here.
Run: sage -python D10_knots.py  (needs knot-tables/pylib on the path)

Used in: Section 4, the test of 112 knots. The saved output is ../../outputs/D10_knots.out.
PYLIB, the first argument, is the folder that holds Regina's Python package.
"""
import sys,random,time
sys.path.insert(0,sys.argv[1])
import regina
A=[1,-3];B=[2,1,-3,-2];inv=lambda w:[-x for x in reversed(w)]
W=[-1,2,2,1,2,2,1,2,2,2,1,2,2,2,1,2,-1,2,-1,-1]
def red(w):
    o=[]
    for g in w:
        if o and o[-1]==-g:o.pop()
        else:o.append(g)
    return o
U=red(sum(([A,B][abs(x)-1] if x>0 else inv([A,B][abs(x)-1]) for x in W),[]))
def diagram(n,S,mirror):
    """bottom to top on a stack of arc ends; returns crossings as (bl,br,tr,tl,over_is_bl_tr)"""
    beta=red(sum(([1 if k>0 else -1]*abs(k)+U+[-1 if k>0 else 1]*abs(k) for k in S),[]))
    link={};X=[];cnt=[0]
    def new():cnt[0]+=1;return cnt[0]
    glue=[]
    st=[]
    def cup(i):a,b=new(),new();glue.append((a,b));st[i:i]=[a,b]
    def cap(i):glue.append((st[i],st[i+1]));del st[i:i+2]
    def cr(i,sg):
        a,b,c,e=st[i],st[i+1],new(),new();X.append((a,b,c,e,(sg>0)!=mirror));st[i],st[i+1]=e,c
    cup(0);cup(1)                                   # the two strands and their return strands
    cup(1)
    for g in reversed(beta):cr(abs(g)-1,g)
    cap(0)
    cup(2);cr(1,1);cr(1,1);cap(0)                    # clasp
    for _ in range(n):cr(0,-1)
    cap(1);cap(0);assert not st
    return X,glue
def pdcode(X,glue):
    # ends: every number is one end at a crossing or an end of a cup/cap; union them into arcs
    par={}
    def f(x):
        par.setdefault(x,x)
        while par[x]!=x:x=par[x]
        return x
    for a,b in glue:par[f(a)]=f(b)
    at={}
    for i,x in enumerate(X):
        for j in range(4):at.setdefault(f(x[j]),[]).append((i,j))
    assert all(len(v)==2 for v in at.values())
    todo={(i,j) for i in range(len(X)) for j in range(4)};comps=0;num=0;lab={};inc={}
    while todo:
        comps+=1;cur=min(todo);first=cur
        while 1:
            num+=1;i,j=cur;todo.discard(cur);inc[cur]=1;lab[cur]=num
            o=(i,(j+2)%4);todo.discard(o);e=at[f(X[i][o[1]])];nx=e[0] if e[1]==o else e[1]
            if nx==first:lab[o]=lab[first];break
            lab[o]=num+1;cur=nx
    code=[];wr=0
    for i,x in enumerate(X):
        un=(1,3) if x[4] else (0,2);ov=(0,2) if x[4] else (1,3)
        j=un[0] if (i,un[0]) in inc else un[1];k=ov[0] if (i,ov[0]) in inc else ov[1]
        code.append([lab[(i,(j+r)%4)] for r in range(4)])
        # places 0..3 are counterclockwise. Under strand enters at j. Positive crossing: the over strand
        # crosses it from left to right as seen along the under strand; it enters on the left, place j+3.
        wr+=1 if (k-j)%4==3 else -1
    return code,comps,wr
def V(n,S,mirror=False):
    X,g=diagram(n,S,mirror);code,comps,wr=pdcode(X,g)
    if not code:raise ValueError
    L=regina.Link.fromPD(code);assert L.countComponents()==1==comps and L.isClassical()
    assert L.writhe()==wr,(L.writhe(),wr)
    j=L.jones(regina.Algorithm.Treewidth);v={}
    for e in range(j.minExp(),j.maxExp()+1):
        c=int(j[e].stringValue()) 
        if c:assert e%2==0;v[e//2]=c
    assert sum(v.values())==1 and sum(e*c for e,c in v.items())==0
    return frozenset(e for e,c in v.items() if c%2),len(X),wr
F={0,2,6,8}                                          # recomputed below
def pmul(P,Q):
    r=set()
    for a in P:
        for b in Q:r^={a+b}
    return r
F={0}
for q in([0,1],)*4+([0,1,2],)*2:F=pmul(F,q)
assert F=={i for i,c in enumerate([1,-2,3,-4,4,-4,3,-2,1]) if c%2}
def quotient(P):
    """g with P=f*g, or None"""
    P=set(P);g=set()
    while P:
        m=min(P)
        if max(P)-m<8:return None
        g^={m};P^={m+x for x in F}
    return g
# calibrate the claimed statement on the plain and singly inserted knots
print("trefoil n=1:",sorted(V(1,[])[0]),"writhe",V(1,[])[2])
Vn={};m={}
claimed={0:-6,1:-2,2:-4,3:0,4:-2,5:2}
for n in range(6):
    Vn[n]=V(n,[])[0];q=quotient(Vn[n]^V(n,[0])[0]);assert q is not None and len(q)==1;m[n]=min(q)
print("V(n,empty)",{n:sorted(v) for n,v in Vn.items()});print("m_n",m,"as claimed:",m==claimed)
def solve(T):
    for mir in(False,True):
        P=frozenset(-e for e in T) if mir else T
        for n in range(6):
            q=quotient(P^Vn[n])
            if q is not None:return n,sorted(e-m[n] for e in q),mir
ABF=[{0},{1,3,4},{2,4,5,6,7},{1,2,4,5,6},{3,4,7},{0,1,7},{0,1,2,3,5,6,7},{0,2,3,5,6}]
assert all(quotient(a^b) is None for a in map(frozenset,ABF) for b in map(frozenset,ABF) if a!=b)
print("8 ABF classes reached by",[ (lambda r:(r[0],r[2]))(solve(frozenset(a))) for a in ABF])
rnd=random.Random(20261225);targets=[]
for i,a in enumerate(ABF):
    targets.append((i,set()));targets.append((i,{rnd.choice([-25,-13,17,30])}))
    for terms in(2,4,6):targets.append((i,set(rnd.sample(range(-9,10),terms))))
for g in({0},{-1},{1},{-40},{40},set(range(8)),{-20,20},{-3,-2,-1,0,1}):targets.append((0,g))
good=bad=0;seen=set()
for i,g in targets:
    T=frozenset(set(ABF[i])^pmul(F,g));n,S,mir=solve(T);t0=time.time()
    got,c,wr=V(n,S,mir);ok=got==T;good+=ok;bad+=not ok;seen.add(T)
    print("coset",i,"g",sorted(g),"-> n",n,"S",S,"mirror",mir,"crossings",c,"writhe",wr,"exponents",min(T),"to",max(T),"EQUAL" if ok else "DIFFERENT %s %s"%(sorted(T),sorted(got)),"%.1fs"%(time.time()-t0),flush=True)
# one whole window: all 64 allowed polynomials with exponents in [-5,5]
w=0
for mask in range(1,1<<11):
    T=frozenset(e-5 for e in range(11) if mask>>e&1);r=solve(T)
    if r is None:continue
    w+=1;got,c,wr=V(*r);ok=got==T;good+=ok;bad+=not ok;seen.add(T)
    if not ok:print("window DIFFERENT",sorted(T),r)
print("window [-5,5]: allowed",w);print("equal",good,"different",bad,"distinct targets",len(seen))
