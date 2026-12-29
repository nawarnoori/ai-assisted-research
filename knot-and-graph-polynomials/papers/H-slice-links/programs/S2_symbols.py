"""Independent check (referee) of Lemmas 1, 2, 3 of S1-slice-links.md, starting only from the operators
S_i of (P2): 1->1, e_i->(1-t)e_i-t e_{i+1}, e_{i+1}->-e_i, e_i e_{i+1}->e_i e_{i+1}, t=-1+x.
All coefficients are power series in x, cut off at x^K, over Q.  No file S1_* is used.
Usage: S2_symbols.py n number_of_random_braids seed"""
import sys, random
from fractions import Fraction as F
n=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3])); K=n+3
# ---------- power series
def sm(a,b):
    r=[0]*K
    for i,x in enumerate(a):
        if x:
            for j in range(K-i): r[i+j]+=x*b[j]
    return r
def sa(a,b): return [x+y for x,y in zip(a,b)]
def con(c): return [c]+[0]*(K-1)
T=[-1,1]+[0]*(K-2); Ti=[-1]*K; X=[0,1]+[0]*(K-2)
assert sm(T,Ti)==con(1)
# ---------- operators on the exterior algebra of Z^n: dict J -> dict I -> series (column J), subsets = bitmasks
D=1<<n
def letter(l):
    i=abs(l)-1; b1=1<<i; b2=2<<i; M={}
    for J in range(D):
        h1,h2=J&b1,J&b2; R=J&~(b1|b2)
        if bool(h1)==bool(h2): M[J]={J:con(1)}
        elif l>0:
            if h1: M[J]={R|b1:sa(con(1),[-c for c in T]),R|b2:[-c for c in T]}
            else: M[J]={R|b1:con(-1)}
        else:   # inverse: e_i -> -e_{i+1},  e_{i+1} -> -t^-1 e_i + (1-t^-1) e_{i+1}
            if h1: M[J]={R|b2:con(-1)}
            else: M[J]={R|b1:[-c for c in Ti],R|b2:sa([-c for c in Ti],con(1))}
    return M
def comp(P,Q):
    out={}
    for J,col in Q.items():
        r={}
        for I,c in col.items():
            for H,d in P[I].items():
                v=sm(d,c); r[H]=sa(r[H],v) if H in r else v
        out[J]={H:v for H,v in r.items() if any(v)}
    return out
for i in range(1,n):
    I=comp(letter(i),letter(-i)); assert all(I[J]=={J:con(1)} for J in I)
bits=lambda m:[k for k in range(n) if m>>k&1]
# ---------- Grassmann algebra: variables 0..n-1 = a_i, n..2n-1 = c_i; dict sorted tuple -> coefficient
def gm(p,q,mu,ad,zero=None):
    r={}
    for a,x in p.items():
        sa_=set(a)
        for b,y in q.items():
            if sa_&set(b): continue
            l=list(a+b); s=1
            for i in range(len(l)):               # sign by counting inversions
                for j in range(i+1,len(l)):
                    if l[i]>l[j]: s=-s
            k=tuple(sorted(l)); v=mu(x,y); v=v if s>0 else ([-c for c in v] if isinstance(v,list) else -v)
            r[k]=ad(r[k],v) if k in r else v
    return {k:v for k,v in r.items() if (any(v) if isinstance(v,list) else v)}
ser=lambda p,q:gm(p,q,sm,sa)
num=lambda p,q:gm(p,q,lambda x,y:x*y,lambda x,y:x+y)
def lin(*cp):
    r={}
    for c,p in cp:
        for k,v in p.items(): r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
# normal symbol of an operator: coefficients f_{PQ} with  Y = sum f_{PQ} a_P c_Q, c_Q=c_{q_k}..c_{q_1} so c_Q(e_Q)=1
def normal(Y):
    f={}; Ycol={J:dict(Y.get(J,{})) for J in range(D)}
    def act(P,Q,J):          # a_P c_Q e_J = sign * e_{P u (J-Q)} or 0
        if Q&~J: return None
        R=J&~Q
        if P&R: return None
        s=1
        for q in bits(Q):     # contraction from the left with q_1, then q_2, ...
            s*=(-1)**bin(J&((1<<q)-1)).count('1'); J&=~(1<<q)
        inv=sum(bin(R&((1<<p)-1)).count('1') for p in bits(P))
        return P|R, s*(-1)**inv
    sols=[]
    for Q in sorted(range(D),key=lambda m:bin(m).count('1')):
        col=dict(Ycol[Q])
        for (P,Q2,c) in sols:
            r=act(P,Q2,Q)
            if r: col[r[0]]=sa(col.get(r[0],con(0)),[-r[1]*z for z in c])
        s=act(0,Q,Q)[1]
        for P,c in col.items():
            if any(c): sols.append((P,Q,[s*z for z in c]))
    g={}
    for P,Q,c in sols:
        m=[b for b in bits(P)]+[n+b for b in reversed(bits(Q))]     # a_P c_{q_k}...c_{q_1}
        l=list(m); s=1
        for i in range(len(l)):
            for j in range(i+1,len(l)):
                if l[i]>l[j]: s=-s
        g[tuple(sorted(m))]=[s*z for z in c]
    return g
def limit(g,shift):
    """rescale a=x^{-1/2}A, c=x^{-1/2}C: monomial of degree d gets x^{-(d-shift)/2}; return x->0 value, assert regular"""
    r={}
    for k,c in g.items():
        e=(len(k)-shift); assert e%2==0; e//=2
        assert e<K and (e<=0 or not any(c[:e])),('singular',k,c)
        if e>=0 and c[e]: r[k]=c[e]
    return r
A=lambda i:{(i,):1}; C=lambda i:{(n+i,):1}
def opA(i): return {J:({J|1<<i:con((-1)**bin(J&((1<<i)-1)).count('1'))} if not J>>i&1 else {}) for J in range(D)}
def opC(i): return {J:({J&~(1<<i):con((-1)**bin(J&((1<<i)-1)).count('1'))} if J>>i&1 else {}) for J in range(D)}
def conj(l):
    S,Si=letter(l),letter(-l); im={}
    for i in range(n):
        im[i]=limit(normal(comp(S,comp(opA(i),Si))),1); im[n+i]=limit(normal(comp(S,comp(opC(i),Si))),1)
    return im
def sub(p,im):
    r={}
    for k,v in p.items():
        q={():v}
        for g in k: q=num(q,im[g])
        r=lin((1,r),(1,q))
    return r
s={l:conj(l) for i in range(1,n) for l in (i,-i)}
# ---------- formulas printed in S1, Section 3
for i in range(n-1):
    a1,a2,c1,c2=A(i),A(i+1),C(i),C(i+1); one={():1}
    N2=num(lin((-1,a1)),lin((-1,c1),(2,c2))); N1=num(lin((2,a1),(1,a2)),c2)
    im=s[i+1]
    assert im[i]==num(lin((2,a1),(1,a2)),lin((1,one),(1,N2)))
    assert im[i+1]==num(lin((-1,a1)),lin((1,one),(1,N1)))
    assert im[n+i]==num(c2,lin((1,one),(-1,N2)))
    assert im[n+i+1]==num(lin((-1,c1),(2,c2)),lin((1,one),(-1,N1)))
print('formulas for s_i of Section 3: ok, derived from the operators S_i')
# ---------- supersphere
def pt(xi,eta): return (lin((1,{():1}),(-1,num(xi,eta))),xi,eta)
def form(p,q): return lin((1,num(p[0],q[0])),(1,num(p[1],q[2])),(-1,num(p[2],q[1])))
def refl(p,v): f=form(p,v); return tuple(lin((2,num(f,p[k])),(-1,v[k])) for k in range(3))
sp=lambda im,p:tuple(sub(c,im) for c in p)
p=[pt(C(0),A(0))]
for i in range(1,n): p.append(sp(s[i],p[-1]))
for q in p: assert form(q,q)=={():1} and q[0]==pt(q[1],q[2])[0]
for i in range(n-1):
    im=s[i+1]
    assert sp(im,p[i])==p[i+1] and sp(im,p[i+1])==refl(p[i+1],p[i])
    for j in range(n):
        if j not in (i,i+1): assert sp(im,p[j])==p[j]
for i in range(n):
    assert {k:v for k,v in p[i][1].items() if len(k)==1}=={(n+i,):1}
    assert {k:v for k,v in p[i][2].items() if len(k)==1}=={**{(j,):2 for j in range(i)},(i,):1}
print('Lemma 3: ok for n =',n)
# ---------- conserved odd functions (used for the repair of Proposition 6(c))
v=({():1},{},{})
for q in p: v=refl(q,v)            # rho_{p_n} ... rho_{p_1}(1,0,0)
for i in range(1,n): assert sp(s[i],v)==v
print('product rho_n...rho_1 applied to (1,0,0) is invariant; linear parts:',[{k:c for k,c in v[j].items() if len(k)==1} for j in (1,2)])
# ---------- Lemma 1 and equations (*)
def dl(p,g): return {k[:k.index(g)]+k[k.index(g)+1:]:c*(-1)**k.index(g) for k,c in p.items() if g in k}
def dr(p,g): return {k[:k.index(g)]+k[k.index(g)+1:]:c*(-1)**(len(k)-1-k.index(g)) for k,c in p.items() if g in k}
def slog(g):
    N={k:c for k,c in g.items() if k}; assert g[()]==con(1)
    r={}; P={():con(F(1))}; m=0
    while True:
        P=ser(P,N); m+=1
        if not P: return r
        for k,c in P.items():
            w=[F((-1)**(m+1),m)*z for z in c]; r[k]=sa(r[k],w) if k in r else w
for tr in range(trials):
    w=[random.choice([1,-1])*random.randint(1,n-1) for _ in range(random.randint(2,14))]
    Y={J:{J:con(1)} for J in range(D)}
    for l in w: Y=comp(Y,letter(l))
    G=limit(slog(normal(Y)),2)     # monomials of degree d must be divisible by x^{d/2-1}: this is Lemma 1
    assert () not in G
    im={g:{(g,):1} for g in range(2*n)}
    for l in reversed(w): im={g:sub(im[g],s[l]) for g in im}      # s_beta = s_1 o s_2 o ... o s_l
    Cp={**{i:A(i) for i in range(n)},**{n+j:lin((1,C(j)),(1,dl(G,j))) for j in range(n)}}
    for j in range(n):
        assert sub(im[j],Cp)==lin((1,A(j)),(1,dr(G,n+j))),w
        assert sub(im[n+j],Cp)==C(j),w
print('Lemma 1 and equations (*): ok for',trials,'random braids on',n,'strands')
