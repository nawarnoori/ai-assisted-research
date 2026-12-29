import random,sys
from R4_lib import *
seed,N=int(sys.argv[1]),int(sys.argv[2]); random.seed(seed); out=open(f'R4_t1_seed{seed}_nonzero_lk.txt','w'); n0=0
while n0<N:
    n=random.choice([3,4,4]); bias=random.choice([.5,.65,.8]); 
    w=[(1 if random.random()<bias else -1)*random.randint(1,n-1) for _ in range(random.randint(8,22))]
    # tie in local knots through extra strands is not needed: a_2 of the components varies
    D=Dia(braid_closure(w,n))
    if D.mu!=2: continue
    l=D.lk[0,1]
    if l%4 or l==0: continue
    a=conway_braid(w,n)+[0]*4
    if sum(x*(-4)**(k//2) for k,x in enumerate(a) if k%2): continue
    W=W_all(D); v=pmul(W[0,],W[1,]); w12=W[0,1]; s=1 if a[1]==l else -1; assert a[1]*s==l
    A2=[-sum(k*(k-1)*x for k,x in W[(j,)].items())//6 for j in (0,1)]; n0+=1
    print(l,s*a[3],A2[0],A2[1],ev1(w12)-ev1(v),'|',' '.join(f'{k}:{x}' for k,x in sorted(padd(w12,{k+3*l//2:x for k,x in v.items()},-1).items())),file=out)
