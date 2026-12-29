"""Planar graphs: test N[c,m] in Fitt_{2(c+m)} (weights +-1), and the prime-3 statements (weights +1)."""
import random,sys
from U1_lib import *
from U1_first import check
if __name__=="__main__": random.seed(int(sys.argv[1])); T=int(sys.argv[2])
def stacked(n):
    E=[(0,1),(0,2),(1,2)];F=[(0,1,2),(0,1,2)]
    for v in range(3,n):
        a,b,c=F.pop(random.randrange(len(F)));E+=[(a,v),(b,v),(c,v)];F+=[(a,b,v),(a,c,v),(b,c,v)]
    return n,E
def grid(a,b):
    E=[]
    for i in range(a):
        for j in range(b):
            if i+1<a:E.append((i*b+j,i*b+b+j))
            if j+1<b:E.append((i*b+j,i*b+j+1))
            if i+1<a and j+1<b and random.random()<.4:E.append(random.choice([(i*b+j,i*b+b+j+1),(i*b+j+1,i*b+b+j)]))
    return a*b,E
def prism(k,twist):   # two k-cycles joined by k or 2k edges, plus optional poles
    E=[(i,(i+1)%k) for i in range(k)]+[(k+i,k+(i+1)%k) for i in range(k)]+[(i,k+i) for i in range(k)]
    if twist:E+=[(i,k+(i+1)%k) for i in range(k)]
    n=2*k
    for base in (0,k):
        if random.random()<.5: E+=[(base+i,n) for i in range(k)]; n+=1
    return n,E
def wheel(k): return k+1,[(i,(i+1)%k) for i in range(k)]+[(i,k) for i in range(k)]
def conn(n,E):
    p=list(range(n))
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    for a,b in E:p[f(a)]=f(b)
    return len({f(i) for i in range(n)})==1
def make():
    k=random.random()
    n,E=stacked(random.randint(3,7)) if k<.35 else grid(random.randint(2,3),random.randint(2,4)) if k<.6 else prism(random.randint(3,5),random.random()<.5) if k<.8 else wheel(random.randint(3,8))
    if random.random()<.7:
        for _ in range(random.randint(0,4)):
            F=E[:];F.pop(random.randrange(len(F)))
            if conn(n,F):E=F
    mode=random.random(); M=random.choice([2,3,3,4,5]); out=[]
    for a,b in E:
        z=1 if mode<.25 else M if (mode<.5 and random.random()<.85) else random.randint(1,3)
        if random.random()<.25 and z<=3 and mode>.5:       # a path of z edges
            c=a
            for _ in range(z-1): out.append((c,n));c=n;n+=1
            out.append((c,b))
        else: out+= [(a,b)]*z
    return n,out
def v3(x):
    if x==0:return 99
    k=0
    while x%3==0:x//=3;k+=1
    return k
def phi(d,j):
    f=min(d,(d+1)//2+2)
    return d if j==0 else d-2*j+1 if 2*j<=d else 1 if j<f else 0
if __name__=="__main__":
    S={};least={};bad=0
    for _ in range(T):
        n,E=make(); sg=random.random()<.4
        w=[random.choice([1,1,1,-1]) if sg else 1 for _ in E]
        h=snf(laplacian(n,E,w));N=graph_N(n,E,w);two,hyp,C=check(N,h)
        s=S.setdefault("signed" if sg else "unit",[0]*6)
        s[0]+=1;s[1]+=fitt(h,2)!=1;s[2]+=fitt(h,4)!=1;s[3]+=bool(two);s[4]+=bool(hyp)
        if two or hyp:
            bad+=1
            if bad<4:print("FAIL",n,E,w,h,two,hyp)
        d=sum(x%3==0 for x in h)
        s[5]+=any(v3(C[j])<phi(d,j) for j in range(len(C)))
        for (c,m),x in N.items():
            if d>=2 and 1<=c+m<=d//2:
                k=(d,c,m);least[k]=min(least.get(k,99),v3(x))
    print("columns: graphs, Fitt_2 != 1, Fitt_4 != 1, two-variable failures, hyperbola failures, failures of Theorem 1.7's bounds at 3")
    print(S);print("least v_3(N[c,m]) by (d,c,m), Fitting bound is d-2(c+m):");print({k:least[k] for k in sorted(least)})
