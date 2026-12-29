# l=lk=4k, k any: D=W-t^(3l/2)V1V2. Fit the coefficient c3 of (t-1)^3 in D by a3, l*a2(K_i), l^2, l^3 (exact rational solve), then test the rule.
from fractions import Fraction as Fr
import glob
from R4_lib import pdiv,ev1
from R4_t3b import mulp
rows=[]
for f in glob.glob('R4_t1_seed*_nonzero_lk.txt'):
    for ln in open(f):
        a,b=ln.split('|'); l,a3,p,q,d=map(int,a.split()); D={int(x.split(':')[0]):int(x.split(':')[1]) for x in b.split()}
        rows.append((l,a3,p+q,d,D))
from math import comb
def cu(D,k):
    r=0
    for e,c in D.items():
        b=Fr(1)
        for j in range(k): b=b*(e-j)/(j+1)
        r+=c*b
    return r
X=[([a3,l*A,l,l*l,l**3],cu(D,3)) for l,a3,A,d,D in rows]
assert all(cu(D,0)==cu(D,1)==0 and cu(D,2)==Fr(3*l*l,8) for l,a3,A,d,D in rows)
M=[list(map(Fr,x))+[y] for x,y in X]; piv=[]; r=0
for c in range(5):
    p=next((i for i in range(r,len(M)) if M[i][c]),None)
    if p is None: print('no pivot',c); continue
    M[r],M[p]=M[p],M[r]; q=M[r][c]; M[r]=[x/q for x in M[r]]
    for i in range(len(M)):
        if i!=r and M[i][c]: z=M[i][c]; M[i]=[x-z*y for x,y in zip(M[i],M[r])]
    piv.append(c); r+=1
print('links',len(rows),'solution (a3, l*(a2+a2), l, l^2, l^3):',[(c,str(M[i][5])) for i,c in enumerate(piv)],'consistent',all(not m[5] for m in M[r:]))
sol={c:M[i][5] for i,c in enumerate(piv)}
m=mulp(mulp(mulp([-1,1],[-1,1]),[1,1,1]),[1,0,1]); from collections import Counter; C=Counter()
for l,a3,A,d,D in rows:
    k=l//4; Q=pdiv(D,m); assert Q is not None and sum(Q.values())==k*k
    v_diff=8*ev1(Q); assert v_diff==d
    c3=sum(sol.get(j,0)*x for j,x in enumerate([a3,l*A,l,l*l,l**3])); q1=(c3-12*k*k)/6; assert q1.denominator==1
    assert (d-8*k*k+16*q1)%32==0; C[l,d%32]+=1
print(sorted(C.items()))
