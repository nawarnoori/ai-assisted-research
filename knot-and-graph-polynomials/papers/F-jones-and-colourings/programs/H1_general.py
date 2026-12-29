# Arbitrary closed braids with d=4 (H not assumed divisible by 9): rho = -lambda^2 with lambda = Q(k1,k2;k3,k4) mod 3,
# Q totally alternating mod 3; Lemma 6 (lifting); Lemma 8 (cutting); d=2 links: c1 = D*Q mod 3.
import sys; from H1_check import *
from collections import Counter
def conj(w,g): return list(g)+list(w)+[-a for a in reversed(g)]
C=[1,2,3,4]*10
def rnd(n,l): return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
random.seed(int(sys.argv[2])); n=int(sys.argv[1]); cnt=int(sys.argv[3])
st=Counter(); bad=Counter()
def chk(name,ok):
    st[name]+=1
    if not ok: bad[name]+=1
def randbraid(tr):
    parts=[]
    for _ in range(random.randint(0,3)):
        s=random.randint(0,n-5); parts.append(conj([random.choice([1])*(a+s) for a in C],rnd(n,random.randint(0,2*n))))
    for _ in range(random.randint(0,4)): parts.append(conj([random.choice([1,-1])*random.randint(1,n-1)]*3,rnd(n,random.randint(0,n))))
    for _ in range(tr): parts.append(conj([random.choice([1,-1])*random.randint(1,n-1)],rnd(n,random.randint(0,2*n))))
    random.shuffle(parts); return [g for p in parts for g in p]
def an(w,m): 
    B,c,clean,D,ys,kap,ks=data(w,n,m); Om=form(n); cov=[k.dot(Om)%m for k in ks]
    return B,c,clean,D,ys,kap,ks,cov
z=complex(0.5,3**.5/2)
done=0; tries=0
while done<cnt and tries<50*cnt:
    tries+=1; w=randbraid(n-5)
    B,c,clean,D,ys,kap,ks,cov=an(w,3)
    if c!=4: continue
    done+=1; V=calV(w,n)
    prs,q=Qtensor(w,n,3,cov,ks)
    e=lambda I:1 if (I[0]+I[1])%2==1 else -1
    comp=lambda I:tuple(x for x in range(4) if x not in I)
    lam=q[0,5]
    chk('Q alternating mod 3',all((q[a,b]-(e(I)*lam if J==comp(I) else 0))%3==0 for a,I in enumerate(prs) for b,J in enumerate(prs)))
    chk('V in J_4',V[2]%3==0 and V[3]%3==0 and V[1]%27==0 and V[0]%81==0)
    al=(V[4]-V[2]//3)%3; be=V[2]//3%3; rho=al*be%3
    chk('alpha nonzero',al!=0); chk('c4*(c2/3)=0 mod 3',V[4]*(V[2]//3)%3==0)
    chk('rho=-lambda^2',(rho+lam*lam)%3==0); st['rho=%d'%rho]+=1
    K=np.array(kap); K2=np.array([(v-v[0]*np.array([(-1)**i for i in range(n)],dtype=object))%3 for v in cov])
    for cols in itertools.combinations(range(1,n),4):
        d1=idet(K[:,cols])
        if d1%3: d2=idet(K2[:,cols]); break
    chk('alpha=D mod 3 (kappa_j from k_j)',(al-D*d2*d1)%3==0); st['alpha=%d'%al]+=1
    # Lemma 6: add cubes until H has four factors divisible by 9; rho unchanged
    _,_,clean9,*_=an(w,9); st['H divisible by 9 at start']+=int(clean9)
    # sectional step: two extra crossings give d=2; c1 = D*Q(k1k2;k1k2) mod 3 and it is 0
    w2=w+conj([random.randint(1,n-1)],rnd(n,n))+conj([-random.randint(1,n-1)],rnd(n,n))
    B2,c2,_,DD,y2,k2,s2,cv2=an(w2,3)
    if c2==2:
        V2=calV(w2,n); _,qq=Qtensor(w2,n,3,k2,y2); _,qw=Qtensor(w2,n,3,cv2,s2)
        chk('d=2: c1=D*Q mod 3',(V2[1]-DD*qq[0,0])%3==0); chk('d=2: Q(ab;ab)=0 mod 3',qw[0,0]%3==0)
print('strands',n,'links',done,'of',tries,dict(st)); print('failures',dict(bad))
