# usage: K2_test_AB.py seed seconds nmax ; Theorem A' (exact value of lim V_L/x^j with the signature) and Theorem B on fresh random braids
from K2_alg import *
import random,sys,time
seed,secs,nmax=map(int,sys.argv[1:4]);random.seed(seed);J=Jones();I=J.I;t0=time.time()
def rw(n,l):return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
def piece(n):
    """conjugate of a (partial) full-twist power on random consecutive strands"""
    k=random.randint(2,min(n,6));o=random.randint(0,n-k);per=k if k%2==0 else random.choice([2*k,2*k,k])
    w=[o+i for i in range(1,k)]*per
    if random.random()<.5:w=inv(w)
    g=rw(n,random.randint(0,4));return g+w+inv(g)
def make():
    n=random.randint(3,nmax);w=[];f=random.random()
    for _ in range(random.randint(1,3)):
        w+=piece(n)
        if random.random()<.5:w+=rw(n,random.randint(1,3))
        if len(w)>130:break
    if f<.4:                               # commutator of two pieces: Q tends to vanish
        a,b=piece(n),piece(n);w=a+b+inv(a)+inv(b)+[g for g in rw(n,3) for _ in range(random.randint(1,3))]
    return n,w
st={};bad=0;ex={}
while time.time()-t0<secs:
    n,w=make()
    if len(w)>200 or not w:continue
    q=L(w,n,odd_part=True)
    if q.nu==0 or q.nu>6:continue
    if q.nu<5 and st.get((q.nu,'all'),0)>400:continue
    j=(q.nu+1)//2;v=J(w,n,j+1);e=sum(1 if g>0 else -1 for g in w)
    if q.nu%2==0:
        # canonical bases need odd n: stabilise
        if n%2:w2,n2,q2=w,n,q
        else:w2,n2=w+[n],n+1;q2=L(w2,n2,False)
        ks=[]
        for y in q2.y:
            a=sum((-1)**i*z for i,z in enumerate(y));ks.append([z-a for z in y])
        kap=[]
        for k in ks:                       # <k,e_m> with k=sum a_m w_m, <w_i,y>=y_{i+1}-y_i
            a=[0]
            for z in k:a.append(z-a[-1])
            assert a[-1]==0;kap.append([a[m]-a[m+1] for m in range(n2)])
        Q=q2.Q(kap,ks);T=q2.top(Xpow(Q,j));p,m,mu=goeritz_signature(w,n);sig=p-m-mu
        pred=(-1)**j*pow(I,sig%4,P)*q.T*int(T)%P
        assert q.D*q.top(Xpow(q.Q(),j)) in (q.T*T,-q.T*T)
        z=T
    else:
        c,a,b=q.lead_odd();pred=pow(P-I,(e-n+1)%4,P)*c%P;z=c
        if b:st[(q.nu,'T term not 0')]=st.get((q.nu,'T term not 0'),0)+1
    ok=all(x==0 for x in v[:j]) and v[j]==pred
    for key in ((q.nu,'all'),(q.nu,'lead not 0' if z else 'lead 0'),(q.nu,'torsion' if q.T>1 else 'no torsion')):st[key]=st.get(key,0)+1
    if not ok:bad+=1;print('FAIL',n,q.nu,q.T,w,v,pred,flush=True)
print('seed',seed,'nmax',nmax,'failures',bad)
for k in sorted(st):print('  nu',*k,st[k])
