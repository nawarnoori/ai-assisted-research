"""Referee's check of report D8, section 2, in SageMath, sharing no code with D8.
The braid is multiplied out in the whole Temperley-Lieb algebra TL_4 (14 diagrams, own diagram
multiplication) over F2 and the results are compared with the lemmas.  Also pairwise linking numbers,
which decide the writhe for every orientation.
Run: sage -python D10_algebra.py

Used in: a second check of Lemmas 3.3 to 3.5. It needs SageMath. The saved output is
../../outputs/D10_algebra.out.
"""
from sage.all import GF, LaurentPolynomialRing, ZZ, factor, gcd
from itertools import product
R=LaurentPolynomialRing(GF(2),'s');s=R.gen();d=s+s**-1;t=s**2
# diagram: matching on points bottom 0..3, top 4..7
def key(pairs):return tuple(sorted(tuple(sorted(p)) for p in pairs))
one=key([(i,i+4) for i in range(4)])
def E(i):return key([(i,i+1),(i+4,i+5)]+[(j,j+4) for j in range(4) if j not in(i,i+1)])
def comp(X,Y,b,m,tp):
    """X on top of Y.  Y: b bottom, m top points; X: m bottom, tp top points. Labels: bottoms first."""
    adj={}
    for p,q in Y:adj.setdefault(('y',p),[]).append(('y',q));adj.setdefault(('y',q),[]).append(('y',p))
    for p,q in X:adj.setdefault(('x',p),[]).append(('x',q));adj.setdefault(('x',q),[]).append(('x',p))
    def glue(v):
        if v[0]=='y' and v[1]>=b:return('x',v[1]-b)
        if v[0]=='x' and v[1]<m:return('y',v[1]+b)
        return None
    seen=set();out=[]
    ends=[('y',i) for i in range(b)]+[('x',m+i) for i in range(tp)]
    lab={v:i for i,v in enumerate(ends)}
    for v in ends:
        if v in seen:continue
        c=v
        while 1:
            seen.add(c);c=adj[c][0];seen.add(c);g=glue(c)
            if g is None:break
            c=g
        out.append((lab[v],lab[c]))
    loops=0
    for v in adj:
        if v in seen:continue
        loops+=1;c=v
        while c not in seen:seen.add(c);c=adj[c][0];seen.add(c);c=glue(c)
    return key(out),loops
def mul(X,Y,b=4,m=4,tp=4):
    r={}
    for x,a in X.items():
        for y,c in Y.items():
            k,l=comp(x,y,b,m,tp);r[k]=r.get(k,R(0))+a*c*d**l
    return {k:v for k,v in r.items() if v}
def gen(g):return {one:R(1),E(abs(g)-1):s if g>0 else s**-1}      # crossing divided by A^{+-1}
def braid(w):
    r={one:R(1)}
    for g in w:r=mul(r,gen(g))                                     # first letter on top
    return r
A=[1,-3];B=[2,1,-3,-2];inv=lambda w:[-x for x in reversed(w)]
word=[-1,2,2,1,2,2,1,2,2,2,1,2,2,2,1,2,-1,2,-1,-1]
def red(w):
    o=[]
    for g in w:
        if o and o[-1]==-g:o.pop()
        else:o.append(g)
    return o
u=red(sum(([A,B][abs(x)-1] if x>0 else inv([A,B][abs(x)-1]) for x in word),[]))
def conj(k):return ([1]*k if k>0 else [-1]*-k)+u+([-1]*k if k>0 else [1]*-k)
def lk(w):
    """Twice the pairwise linking numbers, strands named by the starting place at the bottom."""
    pos=[1,2,3,4];L={}
    for g in reversed(w):
        i=abs(g)-1;p=tuple(sorted(pos[i:i+2]));L[p]=L.get(p,0)+(1 if g>0 else -1);pos[i],pos[i+1]=pos[i+1],pos[i]
    return pos,{k:v for k,v in sorted(L.items())}
print("length",len(u),"exponent sum",sum(1 if g>0 else -1 for g in u))
for k in(-2,-1,0,1,2):
    p,L=lk(conj(k));w=lambda e:sum(v*e[a-1]*e[b-1] for (a,b),v in L.items())
    print("k",k,"permutation",p,"crossing sums by pair",L,"| writhe: antiparallel (+-+-)",w((1,-1,1,-1)),"; parallel (+-++)",w((1,-1,1,1)))
cup23=key([(0,2),(3,4),(1,5)]);cap12=key([(0,1),(2,4),(3,5)])     # cup23: 2 bottom, 4 top;  cap12: 4 bottom, 2 top
I2=key([(0,2),(1,3)]);E2=key([(0,1),(2,3)])
def Phi(w):
    r=mul({cap12:R(1)},mul(braid(w),{cup23:R(1)},2,4,4),2,4,2);assert set(r)<={I2,E2};return r.get(I2,R(0)),r.get(E2,R(0))
assert Phi([])==(1,0)
chi=Phi(u)[0]-1
print("A(u)-1 =",chi,"; equals t^-4(1+t)^4(1+t+t^2):",chi==t**-4*(1+t)**4*(1+t+t**2))
for k in range(-6,7):
    a,b=Phi(conj(k));assert a-1==t**k*chi and b*d==1-a
print("A(s1^k u s1^-k)-1 = t^k (A(u)-1) and B = (1-A)/d for k=-6..6: True")
import random;rnd=random.Random(1)
for _ in range(12):
    S=[rnd.randint(-5,5) for _ in range(rnd.randint(2,6))]         # repeats and any order allowed
    a,b=Phi(sum((conj(k) for k in S),[]));assert a-1==sum(t**k for k in S)*chi and b*d==1-a
print("additivity for 12 random products of up to 6 conjugates, any order: True")
# action on the matchings of 4 points
m1=key([(0,1),(2,3)]);m2=key([(0,3),(1,2)])
def act(w):return [mul(braid(w),{m:R(1)},0,4,4) for m in(m1,m2)]
print("u and its conjugates act trivially on M0:",all(act(conj(k))==[{m1:R(1)},{m2:R(1)}] for k in range(-2,3)))
