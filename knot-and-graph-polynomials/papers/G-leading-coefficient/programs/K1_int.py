# nu=4: Top(Q^2/2) as an integer quadratic form in S=2*lk (symmetric 6x6), Q=2(2S1-S2-S3) (curvature projection of 12 lk)
import itertools,random
from math import gcd
pr=list(itertools.combinations(range(4),2)); ix={p:i for i,p in enumerate(pr)}
def S(M,a,b,c,d):
    s=1
    if a>b: a,b,s=b,a,-s
    if c>d: c,d,s=d,c,-s
    return s*M[ix[a,b]][ix[c,d]] if a!=b and c!=d else 0
def Q(M,a,b,c,d): return 2*(2*S(M,a,b,c,d)-S(M,b,c,a,d)-S(M,c,a,b,d))
sg=lambda I,J:(-1)**sum(a>b for a in I for b in J)
co={I:tuple(k for k in range(4) if k not in I) for I in pr}
def top(M):
    t=sum(sg(I,co[I])*sg(J,co[J])*Q(M,*I,*J)*Q(M,*co[I],*co[J]) for I in pr for J in pr); assert t%2==0; return t//2
vars_=[(i,j) for i in range(6) for j in range(i,6)]
def E(v):
    M=[[0]*6 for _ in range(6)]
    for (i,j),x in v.items(): M[i][j]=M[j][i]=x
    return M
d={v:top(E({v:1})) for v in vars_}; g=0
for v in vars_: g=gcd(g,d[v])
for u,v in itertools.combinations(vars_,2): g=gcd(g,top(E({u:1,v:1}))-d[u]-d[v])
print('gcd of Top over all integral S (S=2 lk):',g,'; over S even (a cup b=0, |Tors| arbitrary):',4*g)
# S mod 2 is the pull-back of the linking form on 2-torsion: rank rho <= rank of Tors/2, so 2^rho divides |Tors|
random.seed(1)
for rho in range(0,5):
    h=0
    for _ in range(6000):
        M=[[0]*6 for _ in range(6)]
        F=[[random.randint(0,1) for _ in range(rho)] for _ in range(6)]; lam=[[0]*rho for _ in range(rho)]
        for i in range(rho):
            for j in range(i,rho): lam[i][j]=lam[j][i]=random.randint(0,1)
        for i in range(6):
            for j in range(i,6):
                M[i][j]=M[j][i]=2*random.randint(-3,3)+sum(F[i][a]*lam[a][b]*F[j][b] for a in range(rho) for b in range(rho))
        h=gcd(h,2**rho*top(M))
    print('rank of S mod 2 at most',rho,': gcd of 2^rho*Top over 6000 random S:',h)
