"""Items 1 and 2 (and Theorem C): limit with its sign, for the link, its mirror image and with one component reversed.
Usage: R11_signs.py seed seconds"""
from R11_lib import *
import sys,time,collections
rng=random.Random(int(sys.argv[1]));T0=time.time();LIM=float(sys.argv[2])
def conj(rng,n,z,l): g=rand_word(rng,n,l);return g+z+inv(g)
def family():
    k=rng.choice("ABCDEF") if len(sys.argv)<4 else "G"
    if k=="G": # nullity 5 and 6 on 7 strands: conjugates of full twists on 3 and 5 strands, and one or no further letter
        w=[]
        for c in (0,2,4):
            z=[1+c,2+c]*6; w+=conj(rng,7,z if rng.random()<.6 else inv(z),rng.randint(0,2))
        if rng.random()<.5: w+=conj(rng,7,[1,2]*6,rng.randint(1,4))
        if rng.random()<.6: w+=conj(rng,7,[rng.choice((1,-1,2,-2))*1],rng.randint(0,4))
        return k,7,w
    if k=="A": n=rng.choice((3,5));return k,n,rand_word(rng,n,rng.randint(4,14))
    if k=="B": # products of conjugates of generators of the kernel, times a short word
        n=rng.choice((3,5,5,7));w=[]
        for _ in range(rng.randint(1,2)):
            z=[1,2]*6; w+=conj(rng,n,[rng.choice((1,-1))*0+g for g in (z if rng.random()<.5 else inv(z))],rng.randint(0,3))
        return k,n,w+rand_word(rng,n,rng.randint(0,3 if n<7 else 5))
    if k=="C": # short random word doubled: w and a conjugate inverse, high nullity
        n=rng.choice((4,5,6));w=rand_word(rng,n,rng.randint(2,6));g=rand_word(rng,n,rng.randint(1,4));return k,n,w+g+inv(w)+inv(g)+rand_word(rng,n,rng.randint(0,2))
    if k=="D": # 2- and 3-parallels
        m=rng.choice((2,3));b=rng.choice(([1,1,1],[1,1],[1],[-1,-1,-1],[1,1,1,1]));w=[]
        for g in b:
            i=(abs(g)-1)*m;blk=[i+m+a-c for a in range(m) for c in range(m)]
            w+=blk if g>0 else inv(blk)
        f=rng.randint(-4,2);tw=[x for _ in range(m) for x in range(1,m)];w+=(tw if f>0 else inv(tw))*abs(f)
        return k,2*m,w+rand_word(rng,2*m,rng.randint(0,2))
    if k=="E": # even powers of generators (pretzel like) 
        n=rng.choice((4,5));w=[]
        for _ in range(rng.randint(3,6)): g=rng.choice((1,-1))*rng.randint(1,n-1);w+=[g]*2*rng.randint(1,2)
        return k,n,w
    a,x=rng.choice([(3,[1,2]*6),(4,[1,2,3]*4),(3,[1,2]*3),(2,[1,1]),(3,[1,-2]*3)]);b,y=rng.choice([(3,inv([1,2]*6)),(4,[1,2,3]*4),(3,[1,2]*6),(2,[-1,-1]),(3,[1,1,2,2])])
    return k,a+b-1,x+[g+(a-1 if g>0 else 1-a) for g in y]
cnt=collections.Counter();fails=collections.Counter()
def check(n,w,rev,V,l,Rt,s,mirror):
    pass
while time.time()-T0<LIM:
    batch=[]
    while len(batch)<(40 if len(sys.argv)<4 else 4):
        f,n,w=family()
        if len(w)>(60 if len(sys.argv)<4 else 100): continue
        l=Link(n,w)
        if 1<=l.nu<=6: batch.append((f,n,w,l))
    for (f,n,w,l),V in zip(batch,jones([(n,w) for f,n,w,l in batch])):
        nu=l.nu;j=(nu+1)//2
        s,z=sig_seifert(n,w);assert z==nu
        L=limit(V,j)
        if L is None: fails["order",nu]+=1;print("ORDER FAIL",n,w);continue
        l.data();q=l.Qelt();cnt["links",nu]+=1;cnt["family",f]+=1
        if nu>=2 and (nu<=4 or rng.random()<.3):
            R=l.R();q2={k:12*v for k,v in tensor2elt(R,nu).items()};cnt["Q=12R",nu]+=1
            if q!=q2: fails["Q=12R",nu]+=1;print("Q!=12R",n,w)
        if nu%2==0:
            t=top(divpow(q,j),nu);val=(-1)**j*l.tors*t;e=s
        else:
            A,T=l.AT();X=pmul(divpow(q,j-1),A)
            t=top(X,nu)
            if j>=2:
                t2=top(pmul(divpow(q,j-2),T),nu);t+=t2;cnt["T!=0",nu]+=t2!=0
            t3=l.DK();assert abs(t3)==l.tors
            val=(-1)**(j+1)*l.tors*t;e=s+1
        cnt["nonzero",nu]+=val!=0
        if L!=ipow(e,val): fails["sign",nu]+=1;print("SIGN FAIL",f,n,w,L,e,val)
        # mirror image
        Vm=jones([(n,[-g for g in w])])[0];Lm=limit(Vm,j);sm=sig_seifert(n,[-g for g in w])[0]
        if sm!=-s or Lm!=((-1)**j*L[0],-(-1)**j*L[1]): fails["mirror",nu]+=1;print("MIRROR",n,w)
        # reversal of one component: V changes by t^(-3 lambda); the signature is computed anew from Gordon-Litherland
        lk=linking(n,w)
        if len(lk)>1:
            c=rng.randrange(len(lk));lam=sum(lk[c]);g,mu=sig_GL(n,w,(c,));s2=g-mu
            L2=tuple((-1)**lam*x for x in L);cnt["reversed",nu]+=1;cnt["reversed odd lambda",nu]+=lam%2
            if L2!=ipow(s2+(nu%2),val): fails["reversed",nu]+=1;print("REV FAIL",n,w,c)
print("counts",dict(sorted(cnt.items(),key=str)));print("failures",dict(fails))
