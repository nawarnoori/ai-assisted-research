"""f_1 = N[1,0]+N[0,1] for wheels with k spokes: examples with two invariant factors divisible by p and p not dividing f_1."""
from U1_lib import *
for k in (4,5,8):
    E=[(i,i%k+1) for i in range(1,k+1)]+[(0,i) for i in range(1,k+1)]
    N=graph_N(k+1,E,[1]*len(E));h=snf(laplacian(k+1,E,[1]*len(E)));f=N[(1,0)]+N[(0,1)]
    print("spokes",k,"invariant factors",h,"f_1",f,[(p,f%p) for p in (3,5,7,11) if sum(x%p==0 for x in h)==2])
E=[(0,1),(0,2),(2,3),(1,3),(3,0),(2,1),(0,4),(0,2),(3,5),(0,3),(3,6),(0,1)]     # the referee's graph for p=5
N=graph_N(7,E,[1]*12);h=snf(laplacian(7,E,[1]*12));f=N[(1,0)]+N[(0,1)];print("referee's graph for p=5:",h,"f_1",f,"mod 5:",f%5)
