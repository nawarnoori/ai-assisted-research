"""Item 3: ten knots K_m for each of the eight reference polynomials."""
from R17_lib import *
J0=K(0,[6,8,10]); VJ0=jones(J0); J=consum(J0,flip(J0)); VJ=jones(J)
print('V(J0) mod 2 =',mod(VJ0,2),'; crossings',sum(x[0]=='x' for x in J0),'; determinant',determinant(J0))
print('V(J) from the diagram of the sum = product:',VJ==mul(VJ0,mirror(VJ0)),'; mod 2 =',mod(VJ,2),'; V(J)=1 over Z:',VJ=={0:1},'; exponents',min(VJ),max(VJ))
allv=set(); tot=0
for nm,n,S,mi in TABLE:
    ev=K(n,S); ev=flip(ev) if mi else ev
    V=jones(ev); ok=mod(V,2)=={e:1 for e in REF[nm]}
    s=consum(ev,J); direct=jones(s)==mul(V,VJ)
    fam=[]; P=V
    for m in range(10):
        assert mod(P,2)==mod(V,2); fam.append(tuple(sorted(P.items()))); P=mul(P,VJ)
    print(nm,'reference polynomial right:',ok,'; diagram of K#J agrees with the product:',direct,'; different among ten:',len(set(fam)))
    allv|=set(fam); tot+=10
print('different polynomials over Z in all:',len(allv),'of',tot)
