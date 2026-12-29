"""R9, item 3: insertion of letters gamma=h s_i h^-1. K(gamma beta)=K(beta) cut by <v,.>; Q does not change there;
R of both manifolds, computed from pi_1(Sigma) by R3_tensor.py, agrees there and Q=12R."""
from R3_AB import *
import R3_tensor as RT
rng=random.Random(5);T=float(sys.argv[1]);t0=time.time();N=big=bad=nz=0;rn=rb=rz=0
def qf(B,k1,k2,k3,k4):return B.Q(form(k1),form(k2),k3,k4)
while time.time()-t0<T:
    n=rng.choice([5,5,7]);w=[]
    for _ in range(rng.randrange(1,4)):
        g=rnd(n,rng.randrange(0,4),rng);i=rng.randrange(1,n-1);z=[i,i+1]*6;w+=g+(z if rng.random()<.5 else inv(z))+inv(g)
    w+=rnd(n,rng.randrange(0,3),rng)
    B=Braid(n,w)
    if B.nu<3:continue
    h=rnd(n,rng.randrange(0,6),rng);i=rng.randrange(1,n);g=h+[rng.choice([-1,1])*i]+inv(h)
    v=bword(h,[int(j in(i-1,i)) for j in range(n)]);fv=form(v)
    if all(dot(fv,k)==0 for k in B.K()):continue
    C=Braid(n,g+w);assert C.nu==B.nu-1
    P_=C.K();N+=1
    for k in P_:
        assert bword(w,k)==k and dot(fv,k)==0
    for a,b_ in combinations(P_,2):
        for c,d in combinations(P_,2):
            x=qf(B,a,b_,c,d);y=qf(C,a,b_,c,d);big+=1;nz+=x!=0;bad+=x!=y
    if len(g+w)<=45 and len(P_)>=2:
        R1=RT.proj(RT.tensor(n,w,P_));R2=RT.proj(RT.tensor(n,g+w,P_))
        for a,b_ in combinations(range(len(P_)),2):
            for c,d in combinations(range(len(P_)),2):
                x,y=R1(a,b_,c,d),R2(a,b_,c,d);rn+=1;rz+=x!=0;rb+=x!=y
print("R of Sigma and of Sigma' on P: entries",rn,"not 0",rz,"failures",rb)
print("insertions",N,"entries of Q",big,"not 0",nz,"failures",bad)
