# Two-component links, linking number l (any), V_L(-1)=0.  Theorem 5 and the sharper polynomial statement:
# l=0: W-V1V2=(t-1)^3 (t^2+t+1)(t^2+1) Q with Q(1)=+-a3/4.   l!=0: data is saved for a fit.
import random,sys
from R4_lib import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(seed)
P=[1]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
F=[-1,1]; M3=mul(mul(mul(F,F),F),mul([1,1,1],[1,0,1]))
cnt={}; seen=set()
def c(k,n=1): cnt[k]=cnt.get(k,0)+n
out=open(f'R4_t1_seed{seed}_nonzero_lk.txt','w')
while cnt.get('tried',0)<N:
    n=random.choice([3,3,4,4,4,5]); m=random.randint(6,22)
    mode=random.random()
    w=[random.choice([-1,1])*random.randint(1,n-1) for _ in range(m)]
    if mode<.4: # stacks of a random braid power make larger invariants
        w=w[:m//2]*2
    D=Dia(braid_closure(w,n)); c('tried')
    if D.mu!=2: continue
    l=D.lk[0,1]
    if l%4: continue
    a=conway_braid(w,n); 
    if sum(x*(-4)**(k//2) for k,x in enumerate(a) if k%2): 
        c('det nonzero'); continue
    W=W_all(D); w12=W[0,1]; assert w12 is not None
    v=pmul(W[0,],W[1,]); d=ev1(w12)-ev1(v)
    if l==0:
        a3=a[3] if len(a)>3 else 0
        c('lk0 links'); assert a3%4==0
        key=(tuple(sorted(w12.items())),a3)
        if key not in seen: seen.add(key); c('lk0 distinct')
        c('a3=0' if a3==0 else 'a3=4 mod 8' if a3%8 else 'a3=0 mod 8, nonzero')
        assert (d-16*(a3//4))%32==0
        q=pdiv(padd(w12,v,-1),M3); assert q is not None; assert abs(sum(q.values()))==abs(a3)//4, (w,a3,q)
        assert ev1(q)*-16==d
        if d: c('lk0 W!=v')
        cnt['max|a3|']=max(cnt.get('max|a3|',0),abs(a3))
    else:
        a=a+[0]*4; s=1 if a[1]==l else -1; assert a[1]*s==l
        a2=[conway_a2(W[0,]) if False else 0]
        c('lk!=0 links')
        # a_2 of a knot from V: V''(1)=-6 a2
        A2=[-sum(k*(k-1)*x for k,x in W[(j,)].items())//6 for j in (0,1)]
        print(l,s*a[3],A2[0],A2[1],d,'|',' '.join(f'{k}:{x}' for k,x in sorted(padd({k+0:x for k,x in w12.items()},{k+3*l//2:x for k,x in v.items()},-1).items())),file=out)
print(seed,cnt)
