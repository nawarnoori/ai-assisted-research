# Tests for R16-proofs-of-additions.md. Own programs only.
from R14_lib import *
import random
from math import comb
random.seed(16)
# --- 1. B4 = F(a,b) x| B3
def red_w(w):
    r=[]
    for x in w:
        if r and r[-1]==-x: r.pop()
        else: r.append(x)
    return r
def app(h,w):                      # endomorphism h: generator -> word
    o=[]
    for x in w: o+= h[x] if x>0 else inv(h[-x])
    return red_w(o)
a,b=1,2
s1={a:[a],b:[b,-a]}; s2={a:[b],b:[b,-a,b]}; i1={a:[a],b:[b,a]}; i2={a:[a,-b,a],b:[a]}
co=lambda *hs:(lambda w:__import__('functools').reduce(lambda x,h:app(h,x),reversed(hs),w))
print('1. s1,s2 automorphisms:',all(co(p,q)([g])==[g] for p,q in((s1,i1),(i1,s1),(s2,i2),(i2,s2)) for g in(a,b)),
      ' s1s2s1=s2s1s2:',all(co(s1,s2,s1)([g])==co(s2,s1,s2)([g]) for g in(a,b)))
# faithful check in B4: Artin's action on the free group on x1..x4
def art(x):
    i=abs(x); h={j:[j] for j in range(1,5)}
    if x>0: h[i]=[i,i+1,-i]; h[i+1]=[i]
    else: h[i]=[i+1]; h[i+1]=[-(i+1),i,i+1]
    return h
def act(w): return [co(*[art(x) for x in w])([j]) for j in range(1,5)]
eq=lambda v,w:act(v)==act(w)
A=[1,-3];B=[2,1,-3,-2]
print('   in B4: s1 b s1^-1=b a^-1',eq([1]+B+[-1],B+inv(A)),' s2 b s2^-1=b a^-1 b',eq([2]+B+[-2],B+inv(A)+B),' s1 a s1^-1=a',eq([1]+A+[-1],A),' (control) b=a',eq(A,B))
fz=[1,2,3]*4
print('   (s1s2s3)^4 central:',all(eq(fz+[g],[g]+fz) for g in(1,2,3)),'; (s1s2s1)^4=((s1s2s1)^2)^2, (s1s2s1)^2=(s1s2)^3:',eq([1,2,1]*2,[1,2]*3))
# --- 2. allowed = q(1)=1,q'(1)=0,q(om)=1,D2=D3
def C(k,j):
    x=1
    for i in range(j): x*=k-i
    return x//[1,1,2,6][j]
def cond(S):
    w=[sum(1 for k in S if k%3==r)%2 for r in range(3)]; D=[sum(C(k,j) for k in S)%2 for j in range(4)]
    return D[0]==1 and D[1]==0 and D[2]==D[3] and w[0]^w[2]==1 and w[1]^w[2]==0
refs={frozenset(x) for x in REF.values()}
rng=range(-7,8); bad=0
for m in range(1<<len(rng)):
    S=[k for i,k in enumerate(rng) if m>>i&1]
    bad+= cond(S)!=(modf(S) in refs)
print('2. all',1<<len(rng),'Laurent polynomials with exponents in [-7,7]: disagreements',bad)
ok=tot=0
while tot<300:                     # Arf from the Seifert matrix-free formula a2 mod 2 : Conway coefficient by skein recursion on V''(1)=-6 a2 is circular; use Alexander from Burau
    m=random.choice([2,3,4,5]); w=[random.choice([-1,1])*random.randint(1,m-1) for _ in range(random.randint(m,14))]
    c,_,V=jones(closure(m,w))
    if c!=1: continue
    # |Delta(-1)| = +-1 mod 8 iff Arf 0 (Levine). Delta(-1) from the reduced Burau matrix at t=-1.
    from fractions import Fraction as Q
    n=m-1; M=[[int(i==j) for j in range(n)] for i in range(n)]
    for x in w:
        i=abs(x)-1; L=[[int(p==q) for q in range(n)] for p in range(n)]
        t=-1; L[i][i]=-t if x>0 else 1
        L[i][i]=1                    # at t=-1: sigma_i = 1 + N, N e = off-diagonal entries, N^2=0
        e=1 if x>0 else -1
        if i>0: L[i][i-1]=e*t
        if i<n-1: L[i][i+1]=e*1
        M=[[sum(M[p][k]*L[k][q] for k in range(n)) for q in range(n)] for p in range(n)]
    T=[[Q(int(p==q)-M[p][q]) for q in range(n)] for p in range(n)]; d=Q(1)
    for i in range(n):
        pv=next((r for r in range(i,n) if T[r][i]),None)
        if pv is None: d=Q(0);break
        if pv!=i: T[i],T[pv]=T[pv],T[i]; d=-d
        d*=T[i][i]
        for r in range(i+1,n):
            g=T[r][i]/T[i][i]
            for k in range(i,n): T[r][k]-=g*T[i][k]
    # det(1-Burau)=Delta(t)(1+t+..+t^{m-1}); at t=-1 this factor is 0 for even m, so only odd m are used
    if m%2==0: continue
    tot+=1; arf=0 if abs(d)%8 in(1,7) else 1
    D2=sum(C(k,2)*x for k,x in V.items());D3=sum(C(k,3)*x for k,x in V.items())
    ok+= D2%2==arf and D3%2==arf and abs(d)%2==1
print('   D2=D3=Arf (Arf from the determinant modulo 8, computed by Burau at t=-1), closed 3- and 5-braids:',ok,'of',tot)
# --- 3. J
D=knot(0,betaS([6,8,10])); c,w,V=jones(D)
VJ=mul(V,{-k:x for k,x in V.items()})
print('3. J0=K(0,{6,8,10}): V mod 2',red(V,2),' V(J) mod 2',red(VJ,2),' V(J)=1 over Z:',VJ=={0:1},' V(J)(1)=',sum(VJ.values()))
# --- 4. exact values in Z[z], z^2=z-1, and distinct classes: see R14_4_misc.out part (c)
def evz(p):
    P=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; r=[0,0]
    for k,x in p.items(): r[0]+=x*P[k%6][0]; r[1]+=x*P[k%6][1]
    return tuple(r)
hz=mul(mul({3:1,0:-1},{1:1,0:-1}),{2:1,0:1});V31={1:1,3:1,4:-1};V51={2:1,4:1,5:-1,6:1,7:-1};V821={7:1,6:-2,5:2,4:-3,3:3,2:-2,1:2}
print('4. at z6 (coordinates 1,z): h',evz(hz),'V31',evz(V31),'V51',evz(V51),'V821',evz(V821),'h(2t-1)',evz(mul(hz,{1:2,0:-1})))
evi=lambda p:sum(x*(1j)**(k%4) for k,x in p.items())
print('   at i: V31,V51,V821 =',evi(V31),evi(V51),evi(V821))
# --- 5. F_9: isotropic vectors exist, but nothing in N of length<=8 in a,b fixes the line
# F_9=F_3[j], j^2=-1 ; w=c(t-i) with i=j, c^2=-j ; elements as pairs
def m9(x,y): return ((x[0]*y[0]-x[1]*y[1])%3,(x[0]*y[1]+x[1]*y[0])%3)
def a9(x,y): return ((x[0]+y[0])%3,(x[1]+y[1])%3)
E9=[(x,y) for x in range(3) for y in range(3)]; cs=[c for c in E9 if m9(c,c)==(0,2)]
def pa(p,q):
    r=dict(p)
    for k,v in q.items():
        r[k]=a9(r.get(k,(0,0)),v)
        if r[k]==(0,0): del r[k]
    return r
sh=lambda p,k,s=(1,0):{e+k:m9(v,s) for e,v in p.items()}
def ac(x,v):
    i=abs(x)-1; v=list(v); M1=(2,0)
    if x>0: n=sh(v[i],1,M1); n=pa(n,v[i+1]) if i<2 else n; n=pa(n,sh(v[i-1],1)) if i>0 else n
    else: n=sh(v[i],-1,M1); n=pa(n,sh(v[i+1],-1)) if i<2 else n; n=pa(n,v[i-1]) if i>0 else n
    v[i]=n; return v
inv9=lambda x:next(y for y in E9 if m9(x,y)==(1,0))
def key(v):
    m=min(min(q) for q in v if q); l=inv9([q[m] for q in v if m in q][0])
    return tuple(tuple(sorted((e-m,m9(x,l)) for e,x in q.items())) for q in v)
for c in cs:
    w={1:c,0:m9(m9(c,(0,1)),(2,0))}; z=pa(w,{0:(1,0)}); v0=[{0:(1,0)},{0:(1,0),1:(1,0)},sh(z,1)]
    wb={-k:x for k,x in w.items()}; n={}
    for e,x in w.items():
        for g,y in wb.items(): n=pa(n,{e+g:m9(x,y)})
    seen={key(v0)}; fr=[(0,v0)]; col=0; W={1:A,-1:inv(A),2:B,-2:inv(B)}
    for _ in range(7):
        nf=[]
        for l0,v in fr:
            for l,x in W.items():
                if l==-l0: continue
                y=v
                for g in reversed(x): y=ac(g,y)
                k=key(y); col+=k in seen; seen.add(k); nf.append((l,y))
        fr=nf
    print('5. F_9, c =',c,' w wbar =',n,'(should be 2,2 at t^1,t^-1) ; sigma_1 fixes v:',ac(1,v0)==v0,'; words of length<=7: lines',len(seen),'coincidences',col)
# --- 6. lifts satisfy (1)-(5)
FZ=[1,-2,3,-4,4,-4,3,-2,1]; ok=0; lifts={'O':{0:1},'31':V31,'51':V51,'821':V821,'52':add({0:1},hz),'10160':add(V31,mul(hz,{1:2,0:-1})),'943':add(V51,hz),'10140':add(V821,mul(hz,{1:2,0:-1}))}
print('6. lifts reduce to the references:',all(set(red(lifts[k],2))==set(REF[k]) for k in REF))
for _ in range(300):
    k=random.choice(list(REF)); G={random.randint(-9,9):1 for _ in range(random.randint(0,5))}
    P=add(lifts[k],mul(dict(enumerate(FZ)),G)); x=evz(P)
    norm=x[0]**2+x[0]*x[1]+x[1]**2
    is3=norm>0
    while norm%3==0 and norm: norm//=3
    shape=(x[1]==0) or (x[1]==-2*x[0])          # integer, or integer multiple of 2z-1
    w3=[sum(v for e,v in P.items() if e%3==r) for r in range(3)]
    ok+= sum(P.values())==1 and sum(e*v for e,v in P.items())==0 and (w3[0]-w3[2],w3[1]-w3[2])==(1,0) and abs(abs(evi(P).real)-1)<1e-9 and abs(evi(P).imag)<1e-9 and is3 and norm==1 and shape
print('   conditions (1)-(5) for random lifts:',ok,'of 300')
