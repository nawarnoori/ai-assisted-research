"""Referee's extra checks for report D8 (needs D10_algebra.py's multiplication and D10_knots.py's
diagrams).  (1) Over the integers: V(n,{0}) - V(n,empty) = unit * (A(u)-1) * (1-t^3)/(1+t).
(2) The isotropic vectors orthogonal to cup1: e=(1,-delta,z) with (z-1)(bar z-1) = -(t+1/t);
search for z with small support over F_p[t,1/t] (expected only for p=2 and p=1 mod 8).
Run: sage -python D10_general_p.py PYLIB

Used in: a second check related to Proposition 5.1. The saved output is ../../outputs/D10_general_p.out.
PYLIB is the folder that holds Regina's Python package.
"""
import sys,io,contextlib,itertools,os
here=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,here)
from sage.all import ZZ,GF,LaurentPolynomialRing,primes
src=open(here+"/D10_algebra.py").read().split('print("length"')[0]
src=src.replace("GF(2),'s'","ZZ,'s'").replace("d=s+s**-1","d=-(s+s**-1)")
ns={};exec(src,ns);R=ns['R'];s=ns['s'];t=s**2;mul=ns['mul'];braid=ns['braid'];u=ns['u'];key=ns['key']
cup23=key([(0,2),(3,4),(1,5)]);cap12=key([(0,1),(2,4),(3,5)]);I2=key([(0,2),(1,3)]);E2=key([(0,1),(2,3)])
r=mul({cap12:R(1)},mul(braid(u),{cup23:R(1)},2,4,4),2,4,2);A0=r[I2]
print("A(u)-1 over Z:",A0-1);print("B*d = 1-A over Z:",r[E2]*ns['d']==1-A0)
k=open(here+"/D10_knots.py").read().split("F={0,2,6,8}")[0].replace("return frozenset(e for e,c in v.items() if c%2),len(X),wr","return v")
kn={};exec(k,kn);V=kn['V'];L=lambda v:sum(c*t**e for e,c in v.items())
for n in range(6):
    D=L(V(n,[0]))-L(V(n,[]));N=(A0-1)*(1-t**3)
    ok=[(sg,j) for sg in(1,-1) for j in range(-40,41) if D*(1+t)==sg*s**j*N]
    ob=[(sg,j) for sg in(1,-1) for j in range(-40,41) if D*(1+t)==sg*s**j*N.subs(s=s**-1)]
    print("n",n,"V difference = unit*(A-1)(1-t^3)/(1+t): (sign, power of s)",ok,"bar version",ob)
for p in primes(20):
    S=LaurentPolynomialRing(GF(p),'t');T=S.gen();f=None
    for a,b in itertools.product(GF(p),repeat=2):
        w=a+b*T
        if w*(a+b*T**-1)==-(T+T**-1):f=w;break
    print("p",p,"z-1 =",f)
