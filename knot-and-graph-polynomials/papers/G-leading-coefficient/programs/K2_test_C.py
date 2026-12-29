from K2_cover import *
from K2_alg import L
import sys,random,time
def compare(w,n):
    """checks Q = 12 eps R on H^1; returns (nu,tors,number of non-zero Q entries, set of eps, l table)"""
    assert n%2
    nu,tor,al,l,C=ell(w,n);q=L(w,n,False);assert C['chi']==0,C['chi'];assert (nu,tor)==(q.nu,q.T),((nu,tor),(q.nu,q.T))
    if nu<2:return nu,tor,0,set(),{},0
    ks=[]
    for r in al:                    # colours y with y_{i+1}-y_i = alpha_i, moved into W
        y=[0]
        for d in r:y.append(y[-1]+d)
        a=sum((-1)**i*z for i,z in enumerate(y));ks.append([z-a for z in y])
    from K2_alg import mm
    for k in ks:assert [r[0] for r in mm(q.B,[[z] for z in k])]==k,'colouring not fixed by B'
    kap=[]
    for k in ks:
        a=[0]
        for z in k:a.append(z-a[-1])
        kap.append([a[m]-a[m+1] for m in range(n)])
    Q=q.Q(kap,ks)
    def g(a,b,c,d):
        s=1
        if a==b or c==d:return 0
        if a>b:a,b,s=b,a,-s
        if c>d:c,d,s=d,c,-s
        return s*l[(a,b),(c,d)]
    eps=set();nz=0
    for a,b in combinations(range(nu),2):
        for c,d in combinations(range(nu),2):
            R=F(1,3)*(2*g(a,b,c,d)-g(b,c,a,d)-g(c,a,b,d));v=Q.get(((1<<a)|(1<<b),(1<<c)|(1<<d)),0)
            assert g(a,b,c,d)==g(c,d,a,b)
            if v==0 and R==0:continue
            nz+=1;eps.add(v/(12*R) if R else 'R=0,Q!=0')
    return nu,tor,nz,eps,l,len(C['T'])
if __name__=='__main__':
    random.seed(int(sys.argv[1]));secs=int(sys.argv[2]);t0=time.time()
    def inv(w):return [-x for x in reversed(w)]
    fixed=[('T(3,6)',[1,2]*6,3),('mirror',[-1,-2]*6,3),('T(3,3)+..',[1,2]*3+[1,1],3),('T(4,4) stab',[1,2,3]*4+[4],5),('T(3,12)',[1,2]*12,3),('unlink',[],3)]
    def rw(n,l):return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
    tot={}
    def one(name,w,n):
        t=time.time();nu,tor,nz,eps,l,N=compare(w,n)
        print(name if len(w)<30 else name+' (word below)','n',n,'nu',nu,'Tors',tor,'tets',N,'non-zero entries',nz,'eps',{str(x) for x in eps},'l_max',str(max([abs(x) for x in l.values()],default=0)),'half-integral' if any(x.denominator==2 for x in l.values()) else '','%.0fs'%(time.time()-t),w,flush=True)
        tot.setdefault((nu,tuple(sorted(map(str,eps)))),0);tot[nu,tuple(sorted(map(str,eps)))]+=1
    if len(sys.argv)>3:
        for f in fixed:one(*f)
    while time.time()-t0<secs:
        n=random.choice([3,5,5,5]);w=[]
        for _ in range(random.randint(1,2)):
            k=3 if n==3 else random.choice([3,4]);o=random.randint(0,n-k);x=[o+i for i in range(1,k)]*(6 if k==3 else 4)
            g=rw(n,random.randint(0,3));w+=g+(x if random.random()<.6 else inv(x))+inv(g)
        w+=rw(n,random.choice([0,0,1,2])) 
        i=random.randint(1,n-1);w+=[i]*random.choice([0,2,3])
        q=L(w,n,False)
        if q.nu<2 or len(w)>45:continue
        one('random',w,n)
    print('summary',tot)
