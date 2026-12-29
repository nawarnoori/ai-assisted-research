from K2_alg import *
import random
J=Jones();I=J.I;random.seed(1)
print('trefoil, hopf, unlink3',[ [J(w,n,3),] for w,n in (([1,1,1],2),([1,1],2),([],3))],'I',I)
# signature convention: find sg,c with V(-1)=i^sigma det
st={}
for _ in range(400):
    n=random.randint(2,6);w=[random.choice([1,-1])*random.randint(1,n-1) for _ in range(random.randint(n,14))]
    l=L(w,n)
    if l.nu:continue
    v=J(w,n,1)[0];p,q,mu=goeritz_signature(w,n)
    assert v in [pow(I,k,P)*l.T%P for k in range(4)],(v,l.T)
    k=next(k for k in range(4) if v==pow(I,k,P)*l.T%P)
    for a in(1,-1):
        for b in(1,-1):
            key=(a,b);st.setdefault(key,[0,0]);st[key][1]+=1;st[key][0]+=(a*(p-q)+b*mu-k)%4==0
print(st)
for w,n in (([1,1,1],2),([1,1],2),([1]*5,2),([1,2]*6,3)): print(w,goeritz_signature(w,n))
