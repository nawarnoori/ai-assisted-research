# Theorem C from the representation formula, summed directly as integer polynomials in T (no use of the finite differences of the proof).
from math import comb,factorial
def Y(n,m):
    P={}
    for q in range(n%2,n+1,2):
        mult=comb(n,(n-q)//2)-(comb(n,(n-q)//2-1) if n>q else 0)
        for l in range(q+1):
            e=m*q*(q+2)+2*q-4*l; P[e]=P.get(e,0)+mult
    lo=min(P); assert all((e-lo)%4==0 for e in P)
    return {(e-lo)//4:c for e,c in P.items()}
def coeff(P,k): # coefficient of x^k with T = x-1
    return sum(c*comb(e,k)*(-1)**(e-k) for e,c in P.items() if e>=k)
bad=0;N=0
for k in range(1,21):
    for m in list(range(1,13))+[25,40]:
        P=Y(2*k,m); c=[coeff(P,i) for i in range(k+1)]; N+=1
        if any(c[:k]) or abs(c[k])!=m**k*factorial(2*k)//factorial(k): bad+=1; print('FAIL',k,m,c)
print('formula (17):',N,'pairs (k<=20, 14 values of m up to 40), failures',bad)
