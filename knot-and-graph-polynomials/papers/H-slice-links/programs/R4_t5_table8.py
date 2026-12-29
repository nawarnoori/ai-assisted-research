# Proposition 8.1: order at t=-1 and leading coefficient of the double Bing doubles.
from R4_lib import *
def order(D):
    V=D.V(); lo=min(V); p={(k-lo)//2:v for k,v in V.items()}; k=0
    while ev1(p)==0: p=pdiv(p,[1,1]); k+=1
    return k,abs(ev1(p))
def bing_all(D):
    ev=cable(D,[2]*D.mu); return Dia(expand(ev,lambda n,q,c: clasp(n,1)+clasp(n,-1)))
for nm,w,n in [('Whitehead',[1,-2,1,-2,-2],3),('Borromean',[1,-2]*3,3),('trivial 2',[],2),('ribbon 2-link',[2,1,1,-2,1,2,-1,-1,-2],3)]:
    D=Dia(braid_closure(w,n)); L=bing_all(D); assert not any(L.lk.values())
    print('Bing double of all components of',nm,'mu',L.mu,'order, |leading coeff|',order(L),'maximal order',L.mu-1,flush=True)
