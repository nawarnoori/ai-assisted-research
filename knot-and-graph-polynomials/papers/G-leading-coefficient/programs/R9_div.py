"""R9, item 7. (a) Top(alpha_2^j/j!) for integral alternating 4-forms alpha on a lattice of rank 2j: divisibility by 3, j=2..6.
(b) nu=8: 2- and 3-adic valuations of c_4 for closures of products of conjugates of z_2 (action trivial, so |Tors|=1).
(c) the values used for the exact greatest common divisors."""
from R3_AB import *
from math import gcd
rng=random.Random(4)
def alpha2(al,nu):
    """al: dict 4-subset->coefficient; alpha_2 as element of L2 x L2 in the convention of emul (functions det*det)"""
    X={}
    for S,c in al.items():
        for I in combinations(range(4),2):
            J=[x for x in range(4) if x not in I];p=list(I)+J
            sg=(-1)**sum(p[a]>p[b_] for a in range(4) for b_ in range(a+1,4))
            k=(sum(1<<S[x] for x in I),sum(1<<S[x] for x in J));X[k]=X.get(k,0)+sg*c
    return {k:v for k,v in X.items() if v}
def half(X,j,nu):
    """top coefficient of X^j/j! by meeting in the middle"""
    a=j//2;b_=j-a
    def pw(m):
        Z={(0,0):1}
        for i in range(1,m+1):Z={k:v//i for k,v in emul(Z,X).items()} # exact: divided powers are integral
        return Z
    L=pw(a);R=L if a==b_ else pw(b_);f=(1<<nu)-1;t=0
    for (p,q),v in L.items():
        w=R.get((f^p,f^q))
        if w:t+=v*w*wsign(p,f^p)*wsign(q,f^q)
    # X^a/a! * X^b/b! = binom(j,a) X^j/j!
    c=factorial(j)//factorial(a)//factorial(b_);assert t%c==0
    return t//c
for j,N,m in ((2,50,1),(3,100,15),(4,60,12),(5,25,13),(6,12,13)):
    nu=2*j;g=0;nzz=0;mn=None
    for _ in range(N):
        al={}
        for _ in range(m):
            S=tuple(sorted(rng.sample(range(nu),4)));al[S]=rng.choice([-2,-1,1,2])
        t=half(alpha2(al,nu),j,nu);g=gcd(g,t);nzz+=t!=0
    print("(a) j",j,"forms",N,"top not 0",nzz,"gcd of the tops",g,flush=True)
def v(p,x):
    k=0
    while x and x%p==0:x//=p;k+=1
    return k
n=9;S={};best=None
for _ in range(40):
    w=[]
    for _ in range(rng.choice([4,4,5])):
        g=rnd(n,rng.randrange(4,14),rng);i=rng.randrange(1,n-3);w+=g+[i,i+1,i+2,i+3]*10+inv(g)
    B=Braid(n,w);assert B.nu==8 and B.tors==1
    kap,y,DK=Klattice_bases(B);c=int(abs(top_even(B,kap,y)))
    if c:S[(v(2,c),v(3,c))]=S.get((v(2,c),v(3,c)),0)+1;best=gcd(best or 0,c)
print("(b) nu=8, |Tors|=1: (v2,v3) of c_4:",dict(sorted(S.items())),"gcd",best,"predicted exact gcd",3*4**4)
def dfac(k):return 1 if k<=1 else k*dfac(k-2)
for j in range(1,7):
    a=4**j*dfac(2*j+1);b_=12**j;k=j+1;c=factorial(2*k)//factorial(k)
    print("(c) j",j,"T(2j+1,4j+2):",a,"v2",v(2,a),"; T(3,6)^#j:",b_,"; T(2j+2,2j+2):",c,"v2",v(2,c),"lower bounds",6*2**j,3*4**j)
