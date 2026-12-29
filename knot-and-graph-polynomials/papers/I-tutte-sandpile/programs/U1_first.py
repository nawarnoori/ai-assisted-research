"""First test: is N[c,m] in Fitt_{2(c+m)}? Named graphs, random graphs, random weights, R10."""
import random,itertools,sys
from U1_lib import *
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def check(N,h):
    """returns lists of failing (c,m) for the two-variable statement and failing j on the hyperbola"""
    two=[k for k,v in sorted(N.items()) if not divides(fitt(h,2*(k[0]+k[1])),v)]
    r=len(h); C=[0]*(r+1)
    from math import comb
    for (c,m),v in N.items():      # (-X)^c (X/(1-X))^m
        for j in range(c+m,r+1):
            C[j]+=(-1)**c*v*(comb(j-c-m+m-1,m-1) if m else (1 if j==c else 0))
    hyp=[j for j in range(r+1) if not divides(fitt(h,2*j),C[j])]
    return two,hyp,C
K=lambda n:(n,list(itertools.combinations(range(n),2)))
KB=lambda a,b:(a+b,[(i,a+j) for i in range(a) for j in range(b)])
pet=(10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)])
if __name__=="__main__":
    for name,(n,E) in [("K4",K(4)),("K5",K(5)),("K6",K(6)),("K7",K(7)),("K33",KB(3,3)),("K34",KB(3,4)),("K44",KB(4,4)),("K45",KB(4,5)),("Petersen",pet)]:
        w=[1]*len(E);N=graph_N(n,E,w);h=snf(laplacian(n,E,w));t,y,C=check(N,h)
        print(name,"h=",h,"two-variable failures",t,"hyperbola failures",y,"c=",C,flush=True)
        t,y=None,None
    A=[[1,1,0,0,1],[1,1,1,0,0],[0,1,1,1,0],[0,0,1,1,1],[1,0,0,1,1]]
    sg=[[-1,1,0,0,1],[1,-1,1,0,0],[0,1,-1,1,0],[0,0,1,-1,1],[1,0,0,1,-1]]
    R10=[[int(i==j) for j in range(5)]+sg[i] for i in range(5)]
    w=[1]*10;N=matroid_N(R10,w);h=snf(gram(R10,w));print("R10",h,sum(v for k,v in N.items() if k==(0,0)),*check(N,h))
    stat={}
    for trial in range(1500):
        kind=random.choice(["unit","weights"])
        n=random.randint(4,7);pairs=list(itertools.combinations(range(n),2));m=random.randint(n,min(16,len(pairs)+4))
        E=[(i,random.randrange(i)) for i in range(1,n)]+[random.choice(pairs) for _ in range(m-n+1)]
        w=[1]*m if kind=="unit" else [random.choice([-3,-2,-1,1,2,3]) for _ in E]
        h=snf(laplacian(n,E,w));N=graph_N(n,E,w);t,y,C=check(N,h)
        s=stat.setdefault(kind,[0,0,0,0]);s[0]+=1;s[1]+=fitt(h,2)!=1;s[2]+=bool(t);s[3]+=bool(y)
        if (t or y) and s[2]+s[3]<6: print("FAIL",kind,n,E,w,h,t,y,C)
    print("kind: [graphs, with Fitt_2 != 1, two-variable failures, hyperbola failures]",stat)
