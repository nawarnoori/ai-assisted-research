# Theorem D and concordance invariance of Q. usage: seed seconds
from K2_alg import *
import random,sys,time
from math import isqrt
seed,secs=map(int,sys.argv[1:3]);random.seed(seed);J=Jones()
rw=lambda n,l:[random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
def comps(w,n):
    p=list(range(n))
    for g in w:i=abs(g)-1;p[i],p[i+1]=p[i+1],p[i]
    seen=set();c=[0]*n;k=0
    for i in range(n):
        if i not in seen:
            while i not in seen:seen.add(i);c[i]=k;i=p[i]
            k+=1
    return k
def order(w,n,X):
    v=J(w,n,X);return next((i for i,z in enumerate(v) if z),X),v
# A: links bounding disjoint discs in the 4-ball: n discs joined by bands (each band lowers the number of components by one)
t0=time.time();st={}
while time.time()-t0<secs/3:
    n=random.randint(4,8);mu=random.randint(3,min(5,n));w=[];c=n
    while c>mu:
        g=rw(n,random.randint(1,8));b=g+[random.choice([1,-1])*random.randint(1,n-1)]+inv(g)
        if comps(w+b,n)==c-1:w+=b;c-=1
    if not w:continue
    q=L(w,n,False);o,_=order(w,n,mu+1);bound=-(-2*(mu-1)//3);k=(mu,q.nu,o,'Q=0' if not q.Q() else 'Q not 0',int(q.T**.5+.5)**2==q.T)
    st[k]=st.get(k,0)+1
    if o<bound or q.Q() or q.nu!=mu-1:print('VIOLATION',w,n,k)
print('discs with bands: (components, nu, order, Q, |Tors| a square): number');[print('  ',k,st[k]) for k in sorted(st,key=str)]
# B: Theorem D for links with Q=0 on K that need not be slice
t0=time.time();st={}
C=[1,2]*6
while time.time()-t0<secs/3:
    n=random.randint(5,7);w=[]
    for _ in range(random.randint(1,2)):
        a,b=[(lambda g,o:g+[x+o for x in C]+inv(g))(rw(n,random.randint(0,4)),random.randint(0,n-3)) for _ in(0,1)];w+=a+b+inv(a)+inv(b)
    for _ in range(random.randint(0,3)):g=rw(n,2);w+=g+[random.randint(1,n-1)]*random.randint(1,3)+inv(g)
    q=L(w,n,False)
    if q.nu<2 or q.nu>6 or q.Q():continue
    b=-(-2*q.nu//3);o,_=order(w,n,b+1);k=(q.nu,b,o if o<=b else '>');st[k]=st.get(k,0)+1
    if o<b:print('VIOLATION',w,n)
print('links with Q=0: (nu, bound of Theorem D, order): number');[print('  ',k,st[k]) for k in sorted(st,key=str)]
# C: ribbon concordance L -> L' (extra unknotted circles joined to L by bands): c_j/|Tors| must change by a rational square
t0=time.time();tot=0;nz=0;changed=0;bad=0
while time.time()-t0<secs/3:
    n=random.choice([3,4,5]);w=[]
    for _ in range(random.randint(1,2)):
        k=random.randint(2,n);x=[i for i in range(1,k)]*(k if k%2==0 else 2*k);g=rw(n,random.randint(0,2));w+=g+(x if random.random()<.6 else inv(x))+inv(g)
    w+=rw(n,random.randint(0,1));q=L(w,n,False)
    if q.nu not in(2,4) or not q.lead_even():continue
    m=comps(w,n);N=n+random.randint(1,2);u=w[:];c=m+N-n
    ok=True
    for s in range(n,N):               # join the circle s+1 (still a separate strand) to the rest
        for _ in range(50):
            g=rw(s+1,random.randint(2,7));b=g+[random.choice([1,-1])*random.randint(1,s)]+inv(g)
            p=list(range(s+1))
            for h in b:i=abs(h)-1;p[i],p[i+1]=p[i+1],p[i]
            if p[s]!=s:u+=b;break
        else:ok=False
    if not ok or comps(u,N)!=m:continue
    q2=L(u,N,False);tot+=1
    if q2.nu!=q.nu:print('nullity changed',w,u);bad+=1;continue
    a,b=F(q.lead_even())/q.T,F(q2.lead_even())/q2.T;r=abs(b/a) if b else F(0);j=q.nu//2
    o,v=order(u,N,j+1);assert v[j] in [pow(J.I,z,P)*abs(int(q2.lead_even()))%P for z in range(4)]
    if not r or isqrt(r.numerator)**2!=r.numerator or isqrt(r.denominator)**2!=r.denominator:bad+=1;print('NOT A SQUARE',w,n,u,N,a,b)
    changed+=(q.T!=q2.T)
print('ribbon concordances with c_j not 0:',tot,'with different |Tors|:',changed,'failures',bad)
