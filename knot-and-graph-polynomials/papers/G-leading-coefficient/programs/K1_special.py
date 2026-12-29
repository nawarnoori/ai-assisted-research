import random
from K1_core import *
random.seed(5)
def sl(z): return z if z<P//2 else z-P
def df(m): return 1 if m<=1 else m*df(m-2)
print('T(2k,2km): predicted m^k 2^k (2k-1)!!')
for k,m in ((1,1),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(4,1)):
    n=2*k; L=Link(list(range(1,n))*(n*m),n); c=calV(L.word,n,k); print(k,m,'nu',L.nu,'Tors',L.T,'c',[sl(z) for z in c],'formula',L.even(),'predicted',m**k*2**k*df(2*k-1))
print('T(2h+1,2m(2h+1)): predicted (4m)^h (2h+1)!!')
for h,m in ((1,1),(1,2),(1,5),(2,1),(2,2),(3,1)):
    n=2*h+1; L=Link(list(range(1,n))*(2*n*m),n); c=calV(L.word,n,h+1); print(h,m,'nu',L.nu,'Tors',L.T,'c',[sl(z) for z in c],'formula',L.even(),'predicted',(4*m)**h*df(2*h+1))
def rw(n,l): return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
def inv(w): return [-a for a in reversed(w)]
# ribbon links: n discs, bands g sigma^{+-1} g^-1 whose graph is a forest
def perm(w,n):
    p=list(range(n))
    for g in w: i=abs(g)-1; p[i],p[i+1]=p[i+1],p[i]
    return p
tot=0; good=0; q0=0; nus={}
while tot<150:
    n=random.randint(3,8); comp=list(range(n)); w=[]
    for _ in range(random.randint(1,n-1)):
        g=rw(n,random.randint(1,7)); i=random.randint(1,n-1); b=g+[random.choice([1,-1])*i]+inv(g)
        a=[z for z,q in enumerate(perm(b,n)) if q!=z]
        if comp[a[0]]!=comp[a[1]]: o,z=comp[a[0]],comp[a[1]]; comp=[o if q==z else q for q in comp]; w+=b
    L=Link(w,n); mu=len(set(comp))
    if L.nu<2: continue
    c=calV(w,n,mu); tot+=1; good+=all(z==0 for z in c[:mu-1]) and c[mu-1]!=0 and L.nu==mu-1; q0+=not L.Q(); nus[L.nu]=nus.get(L.nu,0)+1
print('ribbon links: order exactly mu-1 and nullity mu-1:',good,'Q=0 on K:',q0,'of',tot,nus)
# nullity 3 with Q=0 on K and c_2 != 0
C=[1,2]*6; cnt=0; found=0; tors=0
for _ in range(400):
    n=5; g,h=rw(n,4),rw(n,4); a=g+C+inv(g); b=h+C+inv(h); w=a+b+inv(a)+inv(b); u=rw(n,3); w=w+u+[1]*random.choice([1,2,3])+inv(u)
    L=Link(w,n)
    if L.nu!=3 or L.Q(): continue
    cnt+=1; c=calV(w,n,3); f=L.odd()
    assert c[0]==c[1]==0 and (c[2]-f[0])%P==0
    if c[2]:
        found+=1; 
        if found<=4: print('nu 3, Q=0, c_2 =',sl(c[2]),'Tors',L.T,'word',w)
print('commutator links nu=3,Q=0:',cnt,'with c_2 not 0:',found)
