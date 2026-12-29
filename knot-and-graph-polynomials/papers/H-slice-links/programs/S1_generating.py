"""Test of Lemma 4: for random 3-braids, the normal symbol of S_beta is exp(G/x) with G regular at x=0,
and with C'=C+dG0/dA (left), A'=A+dG0/dC (right) one has s_beta(A_j)(A,C')=A'_j and s_beta(C_j)(A,C')=C_j."""
import sys,random
from fractions import Fraction as F
sys.argv=['x','3']; exec(open('S1_quandle.py').read().split("P=[None")[0])
D=1<<n
def symbol_letters(w,x):
    t=x-1
    def act(l,v):
        i=abs(l)-1;b1=1<<i;b2=2<<i;v=v[:]
        for J in range(D):
            if J&b1 and not J&b2:
                K=J^b1^b2;p,q=v[J],v[K]
                if l>0: v[J]=(1-t)*p-q; v[K]=-t*p
                else: a=-q/t; v[J]=a; v[K]=(1-t)*a-p
        return v
    M=[]
    for I in range(D):
        v=[F(0)]*D; v[I]=F(1)
        for l in reversed(w): v=act(l,v)
        M.append(v)                      # M[I]=S(e_I)
    # normal symbol: S(e_I)=sum over J subset I of sym[K,J] a_K c_J e_I ; solve recursively by |J|
    def e(I): return I
    def ap(K,J,I): # a_K (increasing product) c_{J} (c in increasing order product) on e_I
        s=1;m=I
        for j in reversed(range(n)):
            if J>>j&1:
                if not m>>j&1: return 0,0
                s*=(-1)**bin(m&((1<<j)-1)).count('1'); m^=1<<j
        for j in reversed(range(n)):
            if K>>j&1:
                if m>>j&1: return 0,0
                s*=(-1)**bin(m&((1<<j)-1)).count('1'); m|=1<<j
        return s,m
    sym={}
    for I in sorted(range(D),key=lambda z:bin(z).count('1')):
        v=M[I][:]
        for (K,J),c in list(sym.items()):
            s,m=ap(K,J,I)
            if s: v[m]-=s*c
        s0,_=ap(0,I,I)
        for K in range(D):
            if v[K]: sym[(K,I)]=v[K]*s0
    return sym
def der(p,k,left=True):
    r={}
    for m,v in p.items():
        if m>>k&1:
            q=bin(m&((1<<k)-1)).count('1') if left else bin(m>>(k+1)).count('1')
            r[m^(1<<k)]=v*(-1)**q
    return r
random.seed(3); worst=0; x=F(1,10**12)
for trial in range(40):
    w=[random.choice([1,-1,2,-2]) for _ in range(random.randint(2,9))]
    sym=symbol_letters(w,x)
    f={K|J<<n: c*x**(-(bin(K).count('1')+bin(J).count('1'))//2) for (K,J),c in sym.items()}   # in A,C
    z={k:v for k,v in f.items() if k}; assert f[0]==1
    lg={};pw_={0:F(1)}
    for q in range(1,n+1): pw_=mul(pw_,z); lg=add((1,lg),(F((-1)**(q+1),q),pw_))
    G0={k:round(float(v*x),6) for k,v in lg.items()}; assert all(abs(v-round(v))<1e-5 for v in G0.values()),(w,G0)
    G0={k:int(round(v)) for k,v in G0.items() if round(v)}
    Cp={('C',j):add((1,C[j]),(1,der(G0,j-1))) for j in range(1,n+1)}
    for j in range(1,n+1): Cp[('A',j)]=A[j]
    for typ,X in (('A',A),('C',C)):
        for j in range(1,n+1):
            p=X[j]
            for l in reversed(w):          # s_beta=s_{l1} s_{l2}...
                if l>0: p=apply(G[l],p)
                else:
                    # inverse automorphism by iteration (nilpotent): solve apply(G,q)=p
                    i=-l; 
                    if not hasattr(add,'inv'): add.inv={}
                    if i not in add.inv:
                        im={}
                        for T_ in ('A','C'):
                            for jj in range(1,n+1):
                                X0=(A if T_=='A' else C)[jj]; im[(T_,jj)]=X0
                        # linear inverse
                        lin={('A',i):add((-1,A[i+1])),('A',i+1):add((1,A[i]),(2,A[i+1])),('C',i):add((2,C[i]),(-1,C[i+1])),('C',i+1):C[i]}
                        for k_,v_ in lin.items(): im[k_]=v_
                        for _ in range(4):
                            for T_ in ('A','C'):
                                for jj in (i,i+1):
                                    X0=(A if T_=='A' else C)[jj]
                                    err=add((1,X0),(-1,apply(G[i],im[(T_,jj)])))
                                    # linear-inverse applied to err
                                    L_={**{('A',q):A[q] for q in range(1,n+1)},**{('C',q):C[q] for q in range(1,n+1)},**lin}
                                    im[(T_,jj)]=add((1,im[(T_,jj)]),(1,apply(L_,err)))
                        add.inv[i]=im
                        for T_ in ('A','C'):
                            for jj in (i,i+1): assert apply(G[i],im[(T_,jj)])==(A if T_=='A' else C)[jj]
                    p=apply(add.inv[i],p)
            lhs=apply(Cp,p)
            rhs=add((1,A[j]),(1,der(G0,n+j-1,False))) if typ=='A' else C[j]
            if lhs!=rhs: worst+=1
print('40 random 3-braids: G0 integral and regular; failures of the generating-function identities:',worst)
