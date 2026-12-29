"""Checks of the symbol calculus. Standard library only.
Part A: S_c on Lambda(E_5) modulo x^3, normal ordered; its parts of degree 2 (at x^1) and 4 (at x^2)
        are compared with Theta=2(h^2+4ef) and Theta^2/2; degrees above 2k must vanish at x^k.
Part B: for random products of conjugates of c^{+-1} on n=7,9 strands, c_j (j=(n-1)/2) from the trace
        program X1_words is compared with the top coefficient of exp(sum of +-Theta_v).
Part C: the ring formula c_j = 8^j(3+sum_m M(C_j,m)3^(j-m)/2^m) is compared with the top coefficient
        for abstract planes, j=3..6.
"""
import itertools,random,subprocess,sys,os
from fractions import Fraction
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__))
def sgn_mul(a,b):
    # sign for e_a ^ e_b, bitmasks, increasing order
    if a&b: return 0
    s=0; a>>=1
    while a: s+=bin(a&b).count('1'); a>>=1
    return -1 if s&1 else 1
# --- symbols: dict (A,B)->coeff for e_A iota_B, e_A increasing, iota_B = iota_{b_k}...iota_{b_1}
#     (so that e_A iota_A is the projection on states containing A). Product of even symbols.
def mul(X,Y):
    Z={}
    for (A,B),c in X.items():
        for (C,Dd),d in Y.items():
            s=sgn_mul(A,C)
            if not s: continue
            s2=sgn_mul(B,Dd)
            if not s2: continue
            # e_A iota_B e_C iota_D -> (e_A e_C)(iota_B iota_D), |A|=|B|,|C|=|D|; moving e_C past iota_B: (-1)^{|B||C|}
            m=(-1)**(bin(B).count('1')*bin(C).count('1'))
            # iota_B iota_D (descending each) = sign * iota_{B|D}: descending lists; reversed order gives e_D e_B sign
            s3=sgn_mul(Dd,B)
            k=(A|C,B|Dd); Z[k]=Z.get(k,0)+c*d*s*s3*m
    return {k:v for k,v in Z.items() if v}
def add(X,Y,c=1):
    Z=dict(X)
    for k,v in Y.items(): Z[k]=Z.get(k,0)+c*v
    return {k:v for k,v in Z.items() if v}
def quad(vs,cs):   # v1^v2 iota_{c2} iota_{c1}
    Z={}
    n=len(vs[0])
    for i in range(n):
        for j in range(i+1,n):
            p=vs[0][i]*vs[1][j]-vs[0][j]*vs[1][i]
            if not p: continue
            for k in range(n):
                for l in range(k+1,n):
                    q=cs[0][k]*cs[1][l]-cs[0][l]*cs[1][k]
                    if q: Z[(1<<i|1<<j,1<<k|1<<l)]=p*q
    return Z
def lin(v,c): return {(1<<i,1<<k):v[i]*c[k] for i in range(len(v)) for k in range(len(c)) if v[i]*c[k]}
def theta(pairs,duals):
    """pairs=[(a_i,b_i)], duals=[(a_i*,b_i*)]: 2(h^2+4ef)"""
    h={}
    for (a,b),(da,db) in zip(pairs,duals): h=add(add(h,lin(a,da)),lin(b,db))
    T=mul(h,h); T={k:2*v for k,v in T.items()}
    for p in pairs:
        for d in duals: T=add(T,quad(p,d),8)
    return T
def expo(X,maxdeg):
    R={(0,0):1}; P={(0,0):1}; k=0
    while P:
        k+=1; P=mul(P,X); P={a:Fraction(v,k) for a,v in P.items()}; R=add(R,P)
    return R
# --- Burau at t=-1
def bvec(g,v):
    v=list(v); i=abs(g)-1; a,b=v[i],v[i+1]
    if g>0: v[i],v[i+1]=2*a-b,a
    else: v[i],v[i+1]=b,2*b-a
    return v
def bcov(g,c): # c o b^{-1}
    n=len(c); return [sum(x*y for x,y in zip(c,bvec(-g,[int(k==m) for k in range(n)]))) for m in range(n)]
def block(n,lo): # symplectic basis of W_S, S=lo..lo+4 (0-based lo)
    def w(i): return [int(k in(lo+i,lo+i+1)) for k in range(n)]
    def f(i): return [(-1 if k==lo+i else 1 if k==lo+i+1 else 0) for k in range(n)]
    ad=lambda x,y:[p+q for p,q in zip(x,y)]; ng=lambda x:[-p for p in x]
    a1,b1,a2,b2=w(0),w(1),ad(w(0),w(2)),w(3); fa1,fb1,fa2,fb2=f(0),f(1),ad(f(0),f(2)),f(3)
    return [(a1,b1),(a2,b2)],[(ng(fb1),fa1),(ng(fb2),fa2)]
# ---------- Part A
def partA():
    n=5; Dg=3
    def tm(a): return [ (a[k-1] if k else 0)-a[k] for k in range(Dg)]
    states=range(1<<n); cols=[]
    word=[i for _ in range(10) for i in (0,1,2,3)]
    M=[]
    for B in states:
        v={B:[1,0,0]}
        for i in word:
            w={}
            for m,c in v.items():
                p,q=m>>i&1,m>>(i+1)&1
                if p==q: w[m]=[x+y for x,y in zip(w.get(m,[0]*Dg),c)]
                elif p: # e_i -> (1-t)e_i - t e_{i+1}
                    t=tm(c); o=m^(3<<i)
                    w[m]=[x+y-z for x,y,z in zip(w.get(m,[0]*Dg),c,t)]; w[o]=[x-z for x,z in zip(w.get(o,[0]*Dg),t)]
                else:
                    o=m^(3<<i); w[o]=[x-y for x,y in zip(w.get(o,[0]*Dg),c)]
            v=w
        M.append(v)
    def symbol(k):
        X={(A,B):M[B][A][k] for B in states for A in M[B] if M[B][A][k]}
        S={}
        # subtract lower terms: <A|e_P iota_Q|B> for Q subset B
        for B in sorted(states,key=lambda b:bin(b).count('1')):
            col={A:X.get((A,B),0) for A in states}
            for (P,Q),c in S.items():
                if Q&~B==0:
                    R=B&~Q
                    s=sgn_mul(Q,R)*sgn_mul(P,R)
                    if s: col[P|R]-=c*s
            for A,c in col.items():
                if c: S[(A,B)]=c
        return S
    S0,S1,S2=symbol(0),symbol(1),symbol(2)
    deg=lambda S:max(bin(k[1]).count('1') for k in S)
    P,Q=block(5,0); Th=theta(P,Q)
    t1={k:v for k,v in S1.items() if bin(k[1]).count('1')==2}
    t2={k:v for k,v in S2.items() if bin(k[1]).count('1')==4}
    h={k:Fraction(v,2) for k,v in mul(Th,Th).items()}
    print("A: x^0 symbol is 1:",S0=={(0,0):1}," degrees at x^1, x^2:",deg(S1),deg(S2))
    print("A: degree 2 part at x^1 = Theta:",t1==Th,";  degree 4 part at x^2 = Theta^2/2:",t2==h,"; Theta^3=0:",mul(mul(Th,Th),Th)=={})
# ---------- Part B
def partB(num7,num9):
    random.seed(4); lines=[];exp=[]
    for n,num in((5,10),(7,num7),(9,num9)):
        for _ in range(num):
            word=[];Om={}
            for r in range(random.randint(1,(n+1)//2)):
                g=[random.choice((1,-1))*random.randint(1,n-1) for _ in range(random.randint(0,6))]
                lo=random.randint(0,n-5); e=random.choice((1,-1))
                c=[i+1+lo for _ in range(10) for i in range(4)]
                if e<0: c=[-i for i in reversed(c)]
                P,Q=block(n,lo)
                for x in reversed(g):   # word order: see below, products act from right to left
                    P=[tuple(bvec(x,v) for v in p) for p in P]; Q=[tuple(bcov(x,v) for v in p) for p in Q]
                Om=add(Om,theta(P,Q),e)
                word=g+c+[-x for x in reversed(g)]+word
            # compress: strand 1 empty
            Om={k:v for k,v in Om.items() if not((k[0]|k[1])&1)}
            j=(n-1)//2; top=((1<<n)-2,(1<<n)-2)
            exp.append((n,int(expo(Om,j).get(top,0)))); 
            lines.append("%d %d %s"%(n,len(word),' '.join(map(str,reversed(word)))))
    out=subprocess.run([HERE+"/X1_words"],input='\n'.join(lines)+'\n',capture_output=True,text=True).stdout.split('\n')
    ok={};nz={}
    for (n,z),l in zip(exp,out):
        c=list(map(int,l.split())); j=(n-1)//2
        good=all(a==0 for a in c[:j]) and (c[j]-z)%59049==0
        ok[n]=ok.get(n,0)+good; nz[n]=nz.get(n,0)+(z!=0)
    print("B: links agreeing with the symbol formula modulo 3^10:",ok,"of 10,%d,%d; non-zero values:"%(num7,num9),nz)
# ---------- Part C
def partC():
    for j in range(3,7):
        n=2*j; u=lambda i:[int(k==i) for k in range(n)]
        # T_v basis: reduce work by multiplying block exponentials one at a time
        R={(0,0):1}
        for v in range(j):
            idx=[v,(v+1)%j]; pr=[(u(2*i),u(2*i+1)) for i in idx]
            Th=theta(pr,pr); E=add(add({(0,0):1},Th),{k:Fraction(x,2) for k,x in mul(Th,Th).items()})
            R=mul(R,E)
        top=((1<<n)-1,)*2
        M=lambda m: Fraction(j,j-m)*comb(j-m,m) if m<=j//2 else 0
        F=8**j*(3+sum(M(m)*Fraction(3**(j-m),2**m) for m in range(j//2+1)))
        z=int(F); v=0
        while z%3==0: z//=3; v+=1
        print("C: j=%d top coefficient %s, formula %s, equal %s, v_3=%d"%(j,R.get(top,0),F,R.get(top,0)==F,v),flush=True)
partA(); partB(int(sys.argv[1]),int(sys.argv[2])); partC()
