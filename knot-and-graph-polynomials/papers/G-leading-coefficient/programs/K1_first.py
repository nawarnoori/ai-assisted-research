import random,sys
from K1_core import *
random.seed(1)
def rw(n,l): return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
stat={}
names=[('T(2,2)',[1,1],2),('T(4,4)',[1,2,3]*4,4),('T(6,6)',[1,2,3,4,5]*6,6),('T(8,8)',[1,2,3,4,5,6,7]*8,8),('T(3,6)',[1,2]*6,3),('O2',[],2),('O4',[],4),('T44+O',[1,2,3]*4,5)]
for nm,w,n in names:
    L=Link(w,n); X=L.nu+2; c=calV(w,n,X); c=[z if z<P//2 else z-P for z in c]
    f=L.even() if L.nu%2==0 else L.odd()
    if L.nu%2: f=(f[0]%P if f[0]%P<P//2 else f[0]%P-P,)+f[1:]
    print(nm,'nu',L.nu,'T',L.T,'c',c,'formula',f,flush=True)
tot=0
while tot<int(sys.argv[1]):
    n=random.choice([2,3,4,5,6,7]); w=rw(n,random.randint(1,14))
    if n>=5 and random.random()<.7:
        for _ in range(random.randint(1,2)):
            g=rw(n,4); o=random.randint(0,n-5); w=(w if random.random()<.4 else w[:random.randint(0,3)])+g+[1+o,2+o,3+o,4+o]*10*1+[-a for a in reversed(g)]
    if random.random()<.3: w=[a for a in w for _ in range(random.choice([1,2,3]))] if len(w)<20 else w
    L=Link(w,n)
    if L.nu==0 and random.random()<.95: continue
    j=(L.nu+1)//2; c=calV(w,n,j+1); f=L.even() if L.nu%2==0 else L.odd()[0]
    ok=all(z==0 for z in c[:j]) and (c[j]-f)%P==0; tot+=1
    k=(L.nu,n%2,L.T>1,c[j]!=0); a=stat.setdefault(k,[0,0]); a[0]+=ok; a[1]+=1
    if not ok and a[1]-a[0]<3: print('FAIL',L.nu,n,w,c,f%P)
for k in sorted(stat): print('nu %d, n odd %d, torsion %d, c_j nonzero %d: %d of %d'%(k+tuple(stat[k])))
