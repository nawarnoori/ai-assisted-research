# smallest |c_2| for nu=4 (and |c_1| for nu=2), odd and even torsion; values confirmed with the planar-matching Jones program. usage: seed seconds
from K2_alg import *
import random,sys,time
from math import gcd
random.seed(int(sys.argv[1]));secs=int(sys.argv[2]);t0=time.time();J=Jones()
rw=lambda n,l:[random.choice([1,-1])*random.randint(1,n-1) for _ in range(l)]
best={};g={};vals={}
while time.time()-t0<secs:
    n=random.choice([5,5,6,6,7]);w=[]
    for _ in range(random.randint(1,4)):
        k=random.randint(2,min(n,6));o=random.randint(0,n-k);x=[o+i for i in range(1,k)]*(k if k%2==0 else 2*k)
        h=rw(n,random.randint(0,2));w+=h+(x if random.random()<.5 else inv(x))+inv(h)
    q=L(w,n,False)
    if q.nu not in(2,4):continue
    c=abs(int(q.lead_even()));k=(q.nu,'odd' if q.T%2 else 'even');g[k]=gcd(g.get(k,0),c);vals.setdefault(k,set()).add(c)
    if c and (k not in best or c<best[k][0]):
        v=J(w,n,q.nu//2+1);assert v[-1] in [pow(J.I,z,P)*c%P for z in range(4)] and not any(v[:-1]);best[k]=(c,q.T,n,w)
for k in sorted(best):print(k,'gcd',g[k],'smallest',best[k][0],'Tors',best[k][1],'strands',best[k][2],best[k][3],'\n   values:',sorted(vals[k])[:25])
