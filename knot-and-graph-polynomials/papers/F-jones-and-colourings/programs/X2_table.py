"""Uses the coefficients in X2_ring9.txt, X2_ring9_6.txt, X2_ring9_7.txt, X2_known.txt.
1. c_j(M_j) against the predicted +-3*8^j modulo 9. 2. Attained minima of v_3(c_j) for each d over products M_j # k T(2,3) with
split circles and nine exponents a, against Theorem X. 3. torus links T(2k,2k), exact, from formula (eq:torus) of Paper E."""
import re
from math import comb,factorial
M=3**20
def read(f): return [[int(z) for z in l.split(":")[1].split()] for l in open(f) if "c mod" in l]
D=10
K=read("X2_known.txt"); ring={0:[1]+[0]*9,1:K[4],2:K[5]}
for j,c in zip((3,4,5),read("X2_ring9.txt")): ring[j]=c[:D]
six=read("X2_ring9_6.txt")
if six: ring[6]=six[0][:D]
seven=read("X2_ring9_7.txt")
if seven: ring[7]=seven[0][:D]
print("1. j: c_j mod 9 and +-3*8^j mod 9:",{j:(ring[j][j]%9,sorted({3*8**j%9,-3*8**j%9})) for j in ring if j>2})
mul=lambda a,b:[sum(a[i]*b[k-i] for i in range(k+1))%M for k in range(D)]
v=lambda a:20 if a==0 else next(k for k in range(21) if a%3**(k+1))
f=lambda d:min(d,(d+1)//2+2)
phi=lambda d,j:d if j==0 else 0 if j>=f(d) else max(d-2*j+1,1)
best={}
for j,c in ring.items():
    for k in range(15-2*j):
        for o in range(15-2*j-k):
            q=c
            for _ in range(k): q=mul(q,K[1])
            q=([0]*o+q)[:D]; d=2*j+k+o
            for a in range(9):
                b=best.setdefault(d,[99]*D)
                for i in range(D): b[i]=min(b[i],v(q[i]))
                q=mul(q,[M-1,1]+[0]*(D-2))
bad=0
for d in sorted(best):
    e=[phi(d,i) for i in range(D)]; ok=best[d]==e; low=any(x<y for x,y in zip(best[d],e)); bad+=low
    print("2. d=%2d level %d f(d)=%d minima %s %s"%(d,min(2*x+i for i,x in enumerate(best[d])),f(d),best[d],"= Theorem X" if ok else "differs, Theorem X: %s"%e))
print("   values below Theorem X:",bad)
def torus(n):                    # A^4=T; returns coefficients of the polynomial in x=T+1
    P={}
    for q in range(n%2,n+1,2):
        m=comb(n,(n-q)//2)-(comb(n,(n-q)//2-1) if n-q>=2 else 0)
        for l in range(q+1): e=q*(q+2)+2*q-4*l; P[e]=P.get(e,0)+m
    lo=min(P); N=(max(P)-lo)//4; c=[0]*(N+1)
    for e,m in P.items(): assert (e-lo)%4==0; c[(e-lo)//4]+=m
    J=n+2; r=[sum(c[i]*comb(i,k)*(-1)**(i-k) for i in range(k,N+1)) for k in range(J)]
    assert r[0]==0; return r[1:]
lev={}
for k in range(1,41):
    r=torus(2*k); i=next(i for i,a in enumerate(r) if a); assert i==k-1 and abs(r[i])==factorial(2*k)//factorial(k)
    vv=lambda a:99 if a==0 else next(z for z in range(999) if a%3**(z+1)); lev[2*k]=min(2*vv(a)+i for i,a in enumerate(r))
    assert all(a==0 or vv(a)>=phi(2*k-2,i) for i,a in enumerate(r))
print("3. T(2k,2k), k<=40: first coefficient +-(2k)!/k! at j=k-1, no violation of Theorem 2: True; levels of T(8,8), T(26,26), T(80,80):",lev[8],lev[26],lev[80])
