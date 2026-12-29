"""Small claims of U1: the wheel W_4, K_5 glued twice, W_4's and triangles glued (prime 3), the loop
counterexample to the text of Theorem 3's formula. N by subsets for one block, products for gluings."""
from itertools import combinations
def N(n,E):
    o={}
    for s in range(1<<len(E)):
        A=[E[i] for i in range(len(E)) if s>>i&1]; l=list(range(n))
        for a,b in A:
            x,y=l[a],l[b]; l=[x if z==y else z for z in l]
        k=len(set(l)); o[k-1,len(A)-n+k]=o.get((k-1,len(A)-n+k),0)+1
    return o
def mul(p,q):
    o={}
    for (a,b),x in p.items():
        for (c,d),y in q.items(): o[a+c,b+d]=o.get((a+c,b+d),0)+x*y
    return o
def v3(x):
    k=0
    while x%3==0: x//=3;k+=1
    return k
W=N(5,[(0,1),(1,2),(2,3),(3,0),(0,4),(1,4),(2,4),(3,4)]); T=N(3,[(0,1),(1,2),(0,2)]); K=N(5,list(combinations(range(5),2)))
print("W_4 N00,N10,N01",W[0,0],W[1,0],W[0,1]); print("two K_5: N[0,2] mod 5 =",mul(K,K)[0,2]%5)
for k in range(1,4):
    for l in range(0,4):
        p={(0,0):1}
        for _ in range(k): p=mul(p,W)
        for _ in range(l): p=mul(p,T)
        assert v3(p[0,k])==v3(p[k,0])==l
print("k wheels and l triangles: v_3(N[0,k])=v_3(N[k,0])=l for k=1..3, l=0..3")
print("edge plus loop: N[1,0] =",N(2,[(0,1),(1,1)])[1,0],"; formula with the loop allowed in M gives 1-1=0")
