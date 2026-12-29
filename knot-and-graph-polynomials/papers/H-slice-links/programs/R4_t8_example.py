from R4_lib import *
from itertools import combinations
for nm,w,n in [('trefoil',[1,1,1],2),('figure-eight',[1,-2,1,-2],3)]:
    D=Dia(braid_closure(w,n)); W3=W_all(Dia(expand(cable(D,[3]))))
    v=ev1(W3[0,]); p=ev1(W3[0,1]); q=ev1(W3[0,1,2]); print('3 parallels of the',nm,': knot',v,'pair',p,'triple',q,' W-prod',q-v**3,' pairs sum',3*(p-v*v),' difference of the sides',q-v**3-3*(p-v*v),flush=True)
