# Large test of Theorems A, B, C of K1. usage: K1_test.py seed seconds nmax
import random,sys,time
from K1_core import *
seed,secs,nmax=map(int,sys.argv[1:4]); random.seed(seed); t0=time.time()
def signature(word,n):
    """signature and nullity of V+V^T for the Seifert surface of the closed braid (sigma_i = positive crossing, V_L of paper E)"""
    gens=[]
    for i in range(1,n):
        pos=[k for k,g in enumerate(word) if abs(g)==i]
        gens+=[(i,a,b) for a,b in zip(pos,pos[1:])]
    m=len(gens); A=[[Fr(0)]*m for _ in range(m)]; e=[1 if g>0 else -1 for g in word]
    for x,(i,a,b) in enumerate(gens):
        A[x][x]=Fr(-(e[a]+e[b]))
        for y,(j,c,d) in enumerate(gens):
            if j==i and c==b: A[x][y]=A[y][x]=Fr(e[b])
            if j==i+1:
                z=1 if a<c<b<d else -1 if c<a<d<b else 0
                A[x][y]=A[y][x]=Fr(z)
    s=0; r=0; act=list(range(m))          # symmetric elimination
    while act:
        p=next((k for k in act if A[k][k]!=0),None)
        if p is None:
            q=next(((k,l) for k in act for l in act if A[k][l]!=0),None)
            if q is None: break
            k,l=q
            for z in act: A[k][z]+=A[l][z]
            for z in act: A[z][k]+=A[z][l]
            p=k
        s+=1 if A[p][p]>0 else -1; r+=1; act.remove(p)
        for k in act:
            f=A[k][p]/A[p][p]
            if f:
                for l in act: A[k][l]-=f*A[p][l]
    empty=sum(1 for i in range(1,n) if i not in [abs(g) for g in word])
    return s,m-r+empty
def rw(n,l): return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
def inv(w): return [-a for a in reversed(w)]
def block(n):
    k=random.choice([h for h in (3,5) if h<=n]); o=random.randint(0,n-k); s=random.choice([1,1,-1]); w=[o+i for i in range(1,k)]*(2*k)
    if random.random()<.35 and n>=4: k=4; o=random.randint(0,n-4); w=[o+1,o+2,o+3]*4      # full twist on 4 strands
    g=rw(n,random.randint(0,5)); return g+(w if s>0 else inv(w))+inv(g)
def make():
    n=random.randint(2,nmax); f=random.random(); w=[]
    if f<.15: return n,rw(n,random.randint(0,16)),'random'
    if f<.7 and n>=3:
        for _ in range(random.randint(1,3)): w+=block(n)
        for _ in range(random.randint(0,2)): g=rw(n,3); w+=g+[random.choice([1,-1])*random.randint(1,n-1)]*random.choice([1,1,2,3])+inv(g)
        return n,w,'blocks'
    if f<.85 and n>=4:                    # connected sum or split union of two pieces
        a=random.randint(2,n-1); sh=random.choice([a-1,a]); m=n-sh
        if m<2: return n,rw(n,5),'random'
        x=rw(a,6) if a<3 or random.random()<.4 else block(a); y=rw(m,6) if m<3 or random.random()<.4 else block(m)
        return n,x+[(abs(q)+sh)*(1 if q>0 else -1) for q in y],'sum' if sh==a-1 else 'split'
    d=random.randint(1,3)
    return n,[q for q in rw(n,6) for _ in range(random.choice([1,2,3,4]))],'twists'
st={}; sg={}; vio=[0,0]; bad=0
while time.time()-t0<secs:
    n,w,fam=make(); L=Link(w,n)
    if L.nu>6 or (L.nu==0 and random.random()<.9): continue
    j=(L.nu+1)//2; c=calV(w,n,j+1); f=(L.even() if L.nu%2==0 else L.odd()[0])%P
    ok=all(z==0 for z in c[:j]) and c[j]==f; bad+=not ok
    for key in ((L.nu,'all'),(L.nu,fam),(L.nu,'n odd' if n%2 else 'n even'),(L.nu,'torsion' if L.T>1 else 'no torsion'),(L.nu,'c_j=0' if f==0 else 'c_j not 0')):
        a=st.setdefault(key,[0,0]); a[0]+=ok; a[1]+=1
    if not ok: print('FAIL',n,w,c,f)
    if L.nu%2==0:                         # sign: V_L/x^j at s=i equals (-1)^j i^sigma |Tors| Top_can, Top_can in the basis <k_j,.>,k_j
        s,nu=signature(w,n); assert nu==L.nu,(nu,L.nu,w)
        e=sum(1 if g>0 else -1 for g in w)
        if n%2==0: w2=w+[n]; L2=Link(w2,n+1)
        else: w2=w; L2=L
        r=L.nu; alt=np.array([(-1)**q for q in range(L2.n)],dtype=object); ks=[y-int(alt.dot(y)) for y in L2.y]
        reg=[]                            # region coordinates -> <k,e_m> = a_{m-1}-a_m
        for k in ks:
            a=[0]
            for z in k: a.append(z-a[-1])
            assert a[-1]==0; reg.append(np.array([a[m]-a[m+1] for m in range(L2.n)],dtype=object))
        X=Link(w2,L2.n); X.Kp=np.array(reg,dtype=object).reshape(r,L2.n); X.Ym=np.array(ks,dtype=object).reshape(r,L2.n).T
        T=divpow(X.Q(),r//2,r).get((tuple(range(r)),)*2,0)
        p=(e-n+1)%4                       # (-i)^p = lead * unit
        lhs=(p*3)%4                       # (-i)^p = i^(3p)
        rhs=(s+2*j)%4
        if f:
            dd=(lhs-rhs)%4; g= (dd==0 and f==(L.T*T)%P) or (dd==2 and f==(-L.T*T)%P)
            a=sg.setdefault(r,[0,0]); a[0]+=g; a[1]+=1
        Qv=X.Q(); 
        if r>=2:                           # Q even, sectional values divisible by 6, pair symmetry
            vio[1]+=1; vio[0]+= any(v%2 for v in Qv.values()) or any(I==J and v%6 for (I,J),v in Qv.items()) or any(Qv.get((J,I),0)!=v for (I,J),v in Qv.items())
print('seed',seed,'nmax',nmax,'failures',bad)
for k in sorted(st,key=str): print('  nu %d %-11s %d of %d'%(k+tuple(st[k])))
print('  sign with signature (c_j not 0):',sg); print('  violations of Q in 2Z, sectional in 6Z, symmetry:',vio)
