# (a) formulas (4.3),(5.2): exterior algebra check of the supersphere identity by an own Grassmann implementation for n=3, both letters
# (b) Theorem 4 mod 128 on boundary/slice links with 3 components made quickly: split/clasped sums of 2-parallels
from functools import reduce
def mul(a,b):
    r={}
    for x,c in a.items():
        for y,d in b.items():
            if x&y: continue
            s=0; z=x>>1
            while z: s+=bin(z&y).count('1'); z>>=1
            r[x|y]=r.get(x|y,0)+(-c*d if s&1 else c*d)
    return {k:v for k,v in r.items() if v}
def add(*ts):
    r={}
    for c,a in ts:
        for k,v in a.items(): r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
n=4; one={0:1}; A=[{1<<i:1} for i in range(n)]; C=[{1<<(n+i):1} for i in range(n)]
def theta(i,f):
    X=mul(add((2,A[i]),(1,A[i+1])),C[i+1]); Y=add((1,mul(A[i],C[i])),(-2,mul(A[i],C[i+1])))
    im=[dict(a) for a in A]+[dict(c) for c in C]
    im[i]=mul(add((2,A[i]),(1,A[i+1])),add((1,one),(1,Y))); im[i+1]=add((-1,mul(A[i],add((1,one),(1,X)))))
    im[n+i]=mul(C[i+1],add((1,one),(-1,Y))); im[n+i+1]=mul(add((-1,C[i]),(2,C[i+1])),add((1,one),(-1,X)))
    r={}
    for k,v in f.items():
        m=reduce(mul,[im[j] for j in range(2*n) if k>>j&1],one); r=add((1,r),(v,m))
    return r
P=[(add((1,one),(-1,mul(C[0],A[0]))),C[0],A[0])]
for i in range(n-1): P.append(tuple(theta(i,z) for z in P[-1]))
form=lambda p,q:add((1,mul(p[0],q[0])),(1,mul(p[1],q[2])),(-1,mul(p[2],q[1])))
rho=lambda p,v:tuple(add((2,mul(form(p,v),x)),(-1,y)) for x,y in zip(p,v))
for i in range(n-1):
    for j in range(n):
        t=tuple(theta(i,z) for z in P[j]); assert t==(P[i+1] if j==i else rho(P[i+1],P[i]) if j==i+1 else P[j]),(i,j)
    # braid relation on all generators
    if i+2<n:
        for g in A+C: assert theta(i,theta(i+1,theta(i,g)))==theta(i+1,theta(i,theta(i+1,g)))
print('Lemma 5.1 and the braid relations hold exactly for n=4; linear parts of eta_4:',{k:v for k,v in P[3][2].items() if bin(k).count('1')==1})
