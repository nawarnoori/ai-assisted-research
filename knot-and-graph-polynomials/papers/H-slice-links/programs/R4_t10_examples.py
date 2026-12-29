from R4_lib import *
def pretzel(p):
    r=len(p); ev=[('u',0)]+[('u',2*j+1) for j in range(r-1)]
    for j,x in enumerate(p): ev+=[('x',2*j,1 if x>0 else -1)]*abs(x)
    return ev+[('n',2*j+1) for j in range(r-2,-1,-1)]+[('n',0)]
for p in [(2,-3,-6),(2,-2,3,-3),(6,-6,3,-3)]:
    D=Dia(pretzel(p)); W=W_all(D); 
    full=tuple(range(D.mu)); print('P',p,'mu',D.mu,'lk',D.lk,'W(-1)',ev1(W[full]) if W[full] else None)
w=[-2,3,2,-1,-2,1,-2,-3,2,2,-3,3,-1,-2,1,-3,3,-2]
D=Dia(braid_closure(w,4)); W=W_all(D); print('(13.1) mu',D.mu,D.lk,{k:ev1(v) for k,v in W.items()})
J={'3_1':([1]*3,2),'4_1':([1,-2,1,-2],3),'5_1':([1]*5,2),'5_2':([1,1,1,2,-1,2],3),'6_2':([1,1,1,-2,1,-2],3),'6_3':([1,1,-2,1,-2,-2],3),'7_1':([1]*7,2)}
for k,(b,n) in J.items():
    W=W_all(Dia(expand(cable(Dia(braid_closure(b,n)),[2])))); print('annulus along',k,ev1(W[0,1]))
