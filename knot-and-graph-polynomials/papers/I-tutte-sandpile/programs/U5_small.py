"""Examples of Section 8 and the table of Section 7 of U4, and K_5 by triangle-star exchanges."""
import sys
sys.dont_write_bytecode=True
from itertools import combinations
from U2_small import N,mul
def show(name,p,h):
    print(name,"K",h,"N10,N01",p[1,0],p[0,1],"f_1",p[1,0]+p[0,1])
K4=N(4,list(combinations(range(4),2))); W=N(5,[(0,1),(1,2),(2,3),(3,0),(0,4),(1,4),(2,4),(3,4)]); T=N(3,[(0,1),(1,2),(0,2)])
show("K_4",K4,"(Z/4)^2"); show("two K_4",mul(K4,K4),"(Z/4)^4"); show("W_4",W,"Z/3+Z/15")
print("16 | 480:",480%16==0,"; 8 | 960:",960%8==0,"; 3 | 104:",104%3==0)
print("table: wheel",[W[k] for k in ((0,0),(1,0),(2,0),(0,1))],"triangle",[T[k] for k in ((0,0),(1,0),(2,0),(0,1))])
# K_5 -> star on 1,2,3 with centre 6 -> star at 1 becomes a triangle -> one parallel edge fewer
E=sorted(combinations(range(1,6),2)); E=[e for e in E if e not in ((1,2),(1,3),(2,3))]+[(1,6),(2,6),(3,6)]
nb=sorted(b if a==1 else a for a,b in E if 1 in (a,b)); assert len(nb)==3
E=[e for e in E if 1 not in e]+list(combinations(nb,2)); E.sort(); S=sorted(set(E))
print("K_5 after two exchanges: vertices 2..6, edges",len(E),"distinct",len(S),"missing",[e for e in combinations(range(2,7),2) if e not in S])
