import sys; from H1_check import *
def conj(w,g): return list(g)+list(w)+[-a for a in reversed(g)]
C=[1,2,3,4]*10
def rnd(n,l): return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
def nu(n,k,extra):
    w=[]
    for _ in range(k):
        s=random.randint(0,n-5); e=random.choice([1,-1]); c=[a+s for a in C]
        if e<0: c=[-a for a in reversed(c)]
        w+=conj(c,rnd(n,random.randint(0,2*n)))
    for _ in range(extra): w+=conj([random.choice([1,-1])*random.randint(1,n-1)]*9 if 0 else [random.randint(1,n-1)]*9,rnd(n,2*n))
    return w
random.seed(int(sys.argv[2])); n=int(sys.argv[1]); cnt=int(sys.argv[3])
from collections import Counter
st=Counter(); bad=Counter()
def chk(name,ok):
    st[name]+=1
    if not ok: bad[name]+=1
for it in range(cnt):
    w=nu(n,random.randint(0,3),random.randint(0,2))+list(range(5,n))
    w=conj(w,rnd(n,n))
    m=9; B,c,clean,D,ys,kap,ks=data(w,n,m)
    if c!=4 or not clean: st['skipped']+=1; continue
    V=calV(w,n); Om=form(n)
    cov=[k.dot(Om)%m for k in ks]
    # orientation: kap may be another basis of the left kernel; express kap = P cov - ..., use D' for the basis cov
    prs,q0=Qtensor(w,n,m,kap,ys)              # trace version, any bases
    e=lambda I:1 if (I[0]+I[1])%2==1 else -1
    comp=lambda I:tuple(x for x in range(4) if x not in I)
    def T(q):
        t=0
        for a,I in enumerate(prs):
            for b,J in enumerate(prs): t+=e(I)*e(J)*q[a,b]*q[prs.index(comp(I)),prs.index(comp(J))]
        return t*5%9        # 5 = 1/2 mod 9
    chk('c2 = D*T mod 9',(V[2]-D*T(q0))%9==0)
    # left kernel basis kappa_j = <k_j,.> - <k_j,e_1> a : change of basis determinant
    alt=np.array([(-1)**i for i in range(n)],dtype=object)
    kap2=[(v-v[0]*alt)%m for v in cov]
    # find P with kap2 = P kap : solve using the unimodular structure (brute through a 4x4 minor)
    K=np.array(kap,dtype=object); K2=np.array(kap2,dtype=object)

    for cols in itertools.combinations(range(1,n),4):
        d1=idet(K[:,cols])
        if d1%3: d2=idet(K2[:,cols]); break
    dP=d2*pow(d1,-1,9)%9; chk('kappa(k_j) is a basis of the left kernel',dP%3!=0)
    D2=D*pow(dP,-1,9)%9
    prs,q1=Qtensor(w,n,m,kap2,ys); prs,q=Qtensor(w,n,m,cov,ks)
    chk('trace version = W version of Q',not np.any((q1-q)%9))
    chk('c2 = D*T (W version)',(V[2]-D2*T(q))%9==0)
    chk('Q symmetric',not np.any((q-q.T)%9))
    ix=lambda I:prs.index(I)
    x1,x2,x3=q[ix((0,1)),ix((2,3))],-q[ix((0,2)),ix((1,3))],q[ix((0,3)),ix((1,2))]
    chk('Bianchi sum 0 mod 9',(x1+x2+x3)%9==0)
    lam=x1%3
    ok=all((q[a,b]-(e(I)*lam if J==comp(I) else 0))%3==0 for a,I in enumerate(prs) for b,J in enumerate(prs))
    chk('Q = lambda*vol mod 3',ok); chk('T = -3 lambda^2 mod 9',(T(q)+3*lam*lam)%9==0)
    alpha=(V[4]-V[2]//3)%3; beta=V[2]//3%3
    chk('V in J_4, 3|c3,27|c0,9|c1',V[2]%3==0 and V[3]%3==0 and V[1]%9==0 and V[0]%27==0)
    chk('alpha = D mod 3',(alpha-D2)%3==0); rho=beta*alpha%3
    chk('rho = -lambda^2',(rho+lam*lam)%3==0); st['rho=%d'%rho]+=1
print('strands',n,dict(st)); print('failures',dict(bad))
