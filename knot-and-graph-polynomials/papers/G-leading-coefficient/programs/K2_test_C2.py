# more cases for Theorem C: nu up to 6, 7 strands, torsion. usage: seed seconds
from K2_test_C import *
random.seed(int(sys.argv[1]));secs=int(sys.argv[2]);t0=time.time()
inv=lambda w:[-x for x in reversed(w)]
rw=lambda n,l:[random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
st={};half=0;alln=0
fixed=[([1,2,3,4,5]*6+[6],7),([1,2,3,4]*10,5),([1,2,3]*8+[4],5)] if len(sys.argv)>3 else []
while time.time()-t0<secs or fixed:
    if fixed:w,n=fixed.pop()
    else:
        n=random.choice([5,5,7]);w=[]
        for _ in range(random.randint(1,3)):
            k=random.choice([2,3,4,n if n==5 else 4]);o=random.randint(0,n-k);x=[o+i for i in range(1,k)]*{2:2,3:6,4:4,5:10}[k]
            g=rw(n,random.randint(0,3));w+=g+(x if random.random()<.6 else inv(x))+inv(g)
        w+=rw(n,random.choice([0,0,1,2]))
        q=L(w,n,False)
        if q.nu<2 or q.nu>6 or len(w)>70 or not q.Q() and random.random()<.7:continue
    nu,tor,nz,eps,l,N=compare(w,n);k=(nu,'torsion' if tor>1 else 'free',tuple(sorted(map(str,eps))));a=st.setdefault(k,[0,0]);a[0]+=1;a[1]+=nz
    half+=any(l[p,p].denominator==2 for p in combinations(range(nu),2));assert all(l[p,p].denominator<=2 for p in combinations(range(nu),2))
    if eps-{-1}:print('FAIL',w,n,eps,flush=True)
print('(nu, torsion, set of eps): links, non-zero entries of Q compared')
for k in sorted(st):print(' ',k,st[k])
print('links with half-integral linking numbers',half)
