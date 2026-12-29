# Section 9 checked on the operator itself: S_c for c=(s1 s2 s3 s4)^10 on five strands, exact integers modulo x^3,
# normal-ordered coefficients e_P iota_Q, compared with exp(x Theta), Theta = 2(h^2+4ef); also Q_c = sum over the 40 crossings.
import itertools
n=5; X=3
def pmul(a,b): 
    r=[0]*X
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            if i+j<X: r[i+j]+=u*v
    return r
def add(d,k,p):
    q=d.setdefault(k,[0]*X)
    for i in range(X): q[i]+=p[i]
def h(vec,i):                      # e_i -> t w, e_{i+1} -> w, t=-1+x
    out={}
    for A,p in vec.items():
        a,b=A>>i&1,A>>(i+1)&1
        if a==b: continue
        A1=A if a else A^(3<<i); A2=A1^(3<<i); q=pmul(p,[-1,1,0]) if a else p
        add(out,A1,q); add(out,A2,q)
    return out
def S(vec,i):
    out={A:list(p) for A,p in vec.items()}
    for A,p in h(vec,i).items(): add(out,A,[-z for z in p])
    return out
col={}
for A in range(32):
    v={A:[1,0,0]}
    for _ in range(10):
        for i in (3,2,1,0): v=S(v,i)
    col[A]=v
bits=lambda A:[i for i in range(n) if A>>i&1]
def eiota(P,Q,B):                  # e_P iota_Q e_B, iota_Q = iota_{q_a}...iota_{q_1}; returns (sign, set) or None
    if Q&~B: return None
    s=1; R=B
    for q in bits(Q):
        s*=(-1)**bin(R&((1<<q)-1)).count('1'); R&=~(1<<q)
    if P&R: return None
    inv=sum(1 for a in bits(P) for b in bits(R) if a>b)
    return s*(-1)**inv, P|R
coef={}
for Q in sorted(range(32),key=lambda A:bin(A).count('1')):
    v={A:list(p) for A,p in col[Q].items()}
    for (P,Q2),p in list(coef.items()):
        r=eiota(P,Q2,Q)
        if r: add(v,r[1],[-r[0]*z for z in p])
    for P,p in v.items():
        if any(p): 
            s=eiota(P,Q,Q)[0]; coef[(P,Q)]=[s*z for z in p]
ok_f=all(p[k]==0 for (P,Q),p in coef.items() for k in range(X) if bin(Q).count('1')>2*k)
print('S_c lies in F (at most 2k pairs in x^k):',ok_f)
# exterior algebra on e_0..e_4 (0..4), e*_0..e*_4 (5..9)
def wedge(a,b):
    r={}
    for A,u in a.items():
        for B,v in b.items():
            if A&B: continue
            s=(-1)**sum(bin(A>>(j+1)).count('1') for j in range(10) if B>>j&1); r[A|B]=r.get(A|B,0)+s*u*v
    return {k:v for k,v in r.items() if v}
def lin(c,star=False): return {1<<(i+(5 if star else 0)):c[i] for i in range(n) if c[i]}
def plus(a,b,f=1):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,0)+f*v
    return {k:v for k,v in r.items() if v}
sym=[{} for _ in range(3)]
for (P,Q),p in coef.items():
    k=bin(Q).count('1')
    if k%2==0 and k//2<3 and p[k//2]:
        t={0:p[k//2]}
        for i in bits(P): t=wedge(t,{1<<i:1})
        for i in reversed(bits(Q)): t=wedge(t,{1<<(i+5):1})
        sym[k//2]=plus(sym[k//2],t)
w=[[1 if i in (k,k+1) else 0 for i in range(n)] for k in range(4)]
lf=lambda c:[sum(c[k]*((i==k+1)-(i==k)) for k in range(4)) for i in range(n)]      # covector <sum c_k w_k, .>
vec=lambda c:[sum(c[k]*w[k][i] for k in range(4)) for i in range(n)]
# symplectic basis: a1=w1,b1=w2, a2=w1+w3, b2=w4   (<w_i,w_{i+1}>=1)
basis=[([1,0,0,0],[0,1,0,0]),([1,0,1,0],[0,0,0,1])]
pair=lambda c,d:sum(x*y for x,y in zip(lf(c),vec(d)))
fl=[z for ab in basis for z in ab]; print('Gram matrix',[[pair(u,v) for v in fl] for u in fl])
H={};E={};F={}
for a,b in basis:
    A,B=lin(vec(a)),lin(vec(b)); As=lin([-z for z in lf(b)],True); Bs=lin(lf(a),True)
    H=plus(plus(H,wedge(A,As)),wedge(B,Bs)); E=plus(E,wedge(A,B)); F=plus(F,wedge(Bs,As))
Th=plus({k:2*v for k,v in wedge(H,H).items()},{k:8*v for k,v in wedge(E,F).items()})
print('symbol degree 0 is 1:',sym[0]=={0:1}); print('symbol of x is Theta:',sym[1]==Th,'terms',len(Th))
print('symbol of x^2 is Theta^2/2:',{k:2*v for k,v in sym[2].items()}==wedge(Th,Th),'terms',len(sym[2]))
# Q_c as the sum over the 40 crossings, and its trace on Lambda^2 M
import itertools
def binv(i,y): y=list(y); y[i],y[i+1]=y[i+1],2*y[i+1]-y[i]; return y
def cb(i,k): k=list(k); k[i],k[i+1]=2*k[i]+k[i+1],-k[i]; return k
unit=lambda i:[int(j==i) for j in range(n)]
prs=list(itertools.combinations(range(n),2)); letters=[0,1,2,3]*10
def Qc(k,g,y,z):
    s=0
    for i in letters:
        s+=(k[i]*g[i+1]-k[i+1]*g[i])*(y[i]*z[i+1]-y[i+1]*z[i]); k,g=cb(i,k),cb(i,g); y,z=binv(i,y),binv(i,z)
    return s
q={}
for a,b in prs:
    for c,d in prs:
        v=Qc(unit(a),unit(b),unit(c),unit(d))
        if v:
            t=wedge(wedge(wedge({1<<a:v},{1<<b:1}),{1<<(d+5):1}),{1<<(c+5):1}); q=plus(q,t)
print('Q_c (40 crossings) = Theta:',q==Th,' trace of Q_c on Lambda^2:',sum(Qc(unit(a),unit(b),unit(a),unit(b)) for a,b in prs))
