"""R9, item 4: A and B are both obtained from L0 by adding k=1,2,3 split unknotted strands and k fusion bands with random paths
(the bands may run through the other new circles). So A and B are concordant, and the concordance A - L0 - B is in general
not a ribbon concordance in either direction. All coefficients come from Kauffman states, not from Theorem A."""
from R3_AB import *
def base(rng):
    while True:
        n=rng.choice([2,3,3,3,4]);u=rng.random()
        if n==2:w=[1]*rng.choice([-4,-2,2,4,3])if True else []
        elif u<.55:
            w=[]
            for _ in range(rng.choice([1,1,2])):
                g=rnd(n,rng.randrange(0,3),rng);i=rng.randrange(1,n-1);z=[i,i+1]*6;w+=g+(z if rng.random()<.5 else inv(z))+inv(g)
            if rng.random()<.4:w+=rnd(n,rng.randrange(1,3),rng)
        elif u<.7:w=[1,2,3]*4 if n==4 else [1,2]*3
        else:w=rnd(n,rng.randrange(3,10),rng)
        if n==2:w=[1 if rng.random()<.5 else -1]*rng.choice([2,3,4])
        if w and len(w)<=30:return n,w
def cyc(n,w):
    p=list(range(n))
    for x in w:i=abs(x)-1;p[i],p[i+1]=p[i+1],p[i]
    lab=[None]*n;c=0
    for i in range(n):
        if lab[i] is None:
            while lab[i] is None:lab[i]=c;i=p[i]
            c+=1
    return lab,c
def births(n,w,k,rng):
    n1=n+k;lab,c=cyc(n1,w);c0=c-k
    # labels of the new strands are c0..c0+k-1
    while True:
        par=list(range(c));W=list(w);ok=True
        def fd(x):
            while par[x]!=x:x=par[x]
            return x
        for _ in range(k):
            g=rnd(n1,rng.randrange(0,7),rng);i=rng.randrange(1,n1)
            pos=list(range(n1))
            for x in g:a=abs(x)-1;pos[a],pos[a+1]=pos[a+1],pos[a]
            a,b_=fd(lab[pos[i-1]]),fd(lab[pos[i]])
            if a==b_ or (a<c0 and b_<c0):ok=False;break
            par[max(a,b_)]=min(a,b_);W+=g+[rng.choice([-1,1])*i]+inv(g)
        if ok:break
    assert cyc(n1,W)[1]==c0
    return n1,W
def data(n,w):
    if n%2==0:n,w=n+1,w+[n]
    B=Braid(n,w);nu=B.nu;J=(nu+1)//2;c=coeffs(n,w,J);assert not any(c[:J])
    sg,_=signature(seifert_sym(n,w));u=sum(1 if g>0 else -1 for g in w)-n+1
    # V/(t+1)^J at s=i is (-i)^u c_J; divide by i^sigma (even nu) or i^(sigma+1) (odd nu)
    e=(-u-sg-(nu%2))%4;assert e%2==0 or c[J]==0
    return nu,B.tors,sg,c[J]*(1 if e==0 else -1)
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time();S={}
    v2=lambda z:(z&-z).bit_length()
    names=["pairs","|Tors| differs","|Tors||Tors'| not a square","2-part of |Tors| differs","nullity or signature differs","c!=0","product of the signed limits not a positive square","2-part of c differs","c differs"]
    while time.time()-t0<T:
        n,w=base(rng)
        A=births(n,w,rng.choice([1,2,2,3] if n<4 else [1,2]),rng);C=births(n,w,rng.choice([1,2,2,3] if n<4 else [1,2]),rng)
        if max(len(A[1]),len(C[1]))>75:continue
        a,b_=data(*A),data(*C);r=S.setdefault(a[0],[0]*9);r[0]+=1
        x=a[1]*b_[1];r[1]+=a[1]!=b_[1];r[2]+=isqrt(x)**2!=x;r[3]+=v2(a[1])!=v2(b_[1]);r[4]+=(a[0]!=b_[0] or a[2]!=b_[2])
        if a[3] or b_[3]:
            y=a[3]*b_[3];r[5]+=1;r[6]+=not(y>0 and isqrt(y)**2==y);r[7]+=v2(a[3])!=v2(b_[3]);r[8]+=a[3]!=b_[3]
    print("; ".join(names))
    for k in sorted(S):print("nu",k,S[k],"" if k%2==0 else "(odd nullity: no claim on c)")
