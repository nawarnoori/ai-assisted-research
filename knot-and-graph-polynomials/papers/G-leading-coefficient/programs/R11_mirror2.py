"""Corollary 4.3(b): links of nullity 2, c_1!=0, for which linking numbers AND signature allow a concordance to the mirror image with some
orientation: there are signs e and a permutation p with -e_i e_k lk(i,k)=lk(p i,p k) and signature of that mirror image = sigma(L).
Usage: seed seconds"""
from R11_lib import *
import sys,time,collections
rng=random.Random(int(sys.argv[1]));T0=time.time();LIM=float(sys.argv[2]);C=collections.Counter();best=[]
def conj(n,z,l): g=rand_word(rng,n,l);return g+z+inv(g)
def allowed(n,w,s,lk):
    c=len(lk)
    for e in itertools.product((1,-1),repeat=c-1):
        e=(1,)+e;rev=tuple(i for i in range(c) if e[i]<0)
        t=[p for p in itertools.permutations(range(c)) if all(-e[i]*e[k]*lk[i][k]==lk[p[i]][p[k]] for i in range(c) for k in range(i))]
        if t:
            g,mu=sig_GL(n,w,rev)
            if -(g-mu)==s: return rev,t[0]
    return None
while time.time()-T0<LIM:
    n=rng.choice((3,4,5));w=[]
    for _ in range(rng.randint(2,5)): z=rng.choice(([1,1],[1,1],[1]*4,[1,2]*3,[1,1,2,2]));w+=conj(n,z if rng.random()<.5 else inv(z),rng.randint(0,3))
    if len(w)>46:continue
    l=Link(n,w)
    if l.nu!=2 or perm_components(n,w)[1]>5: continue
    C["nu=2"]+=1;L=limit(jones([(n,w)])[0],1)
    if L==(0,0): continue
    C["c_1!=0"]+=1;s=sig_seifert(n,w)[0];lk=linking(n,w);a=allowed(n,w,s,lk)
    if a: C["and lk, sigma allow a concordance to a mirror image"]+=1;best.append((len(lk),len(w),n,w,L,s,l.tors,lk,a))
best.sort(key=lambda x:x[:3]);print(dict(C))
for b in best[:3]:
    c,_,n,w,L,s,t,lk,a=b;print("components",c,"braid",n,w,"limit",L,"sigma",s,"Tors",t,"lk",lk,"reversed components",a[0],"permutation",a[1])
    m=[-g for g in w];Lm=limit(jones([(n,m)])[0],1);gm=sig_GL(n,m,a[0]);lam=0
    lm=linking(n,m);lam=sum(lm[i][k] for i in a[0] for k in range(c) if k not in a[0]);sm=gm[0]-gm[1]
    f=lambda L,s:(lambda z:L[0]*z[0]-L[1]*z[1])(ipow(-s,1))
    print("   i^-sigma lim: L",f(L,s),"; that mirror image: sigma",sm,"value",f(tuple((-1)**lam*x for x in L_) if (L_:=Lm) else 0,sm),"; R(ab;ab)",Link(n,w).R()[0,1,0,1],Link(n,m).R()[0,1,0,1])
