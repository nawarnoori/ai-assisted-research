import random
from fractions import Fraction as Q
from R15_zigzag import f,rank,fib
xi=Q(2000,1677);ze=Q(263,250);la=Q(1677,1000)/(xi*ze)**2
L=lambda i,j,k: la**-i*xi**-j*ze**-k
T={'S1':[(1,3,2)]*2,'S2':[(1,3,1),(2,4,3)],'I1':[(2,4,3),(1,2,2)],'I2':[(2,3,3)]*2,'I3':[(2,3,5),(1,2,2)],'I4.0':[(2,3,4)]*2,'I4.b':[(2,3,4),(4,6,5),(3,4,4)],
'I4.c':[(2,3,4),(3,5,3),(3,5,4)],'T.a2':[(3,5,5),(4,5,5),(3,4,4)],'T.a3':[(2,3,4),(4,5,6),(3,4,4)],'N.a1':[(2,4,5),(4,5,5)],'N.a2':[(2,3,5),(4,5,5),(4,5,5)],'N.c':[(2,3,5),(3,5,5),(3,5,3)]}
assert la==Q(4716275733,4426816000) and 1/(xi*ze)==Q(1677,2104)
for k,v in T.items():
    s=sum(L(*t) for t in v); print(k,round(float(s),6),s<=1); assert s<=1
# pictures: tree on points, H edges -> rows
def rows(tree,H):
    n=len(tree)+1; adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(tree): adj[a].append((b,i));adj[b].append((a,i))
    path=[0]*n; st=[(0,-1)]
    while st:
        v,p=st.pop()
        for w,i in adj[v]:
            if w!=p: path[w]=path[v]^(1<<i); st.append((w,v))
    return [path[a]^path[b] for a,b in H]
random.seed(1); worst=0; wr=0; N=60000
theta=1.6956207695598620; import math
gam=1-math.log2(theta); eta=1-3*gam
for t in range(N):
    n=random.randint(3,10); tree=[(random.randrange(max(0,i-random.choice((1,3,9))),i),i) for i in range(1,n)]
    allp=[(a,b) for a in range(n) for b in range(a)]; H=random.sample(allp,random.randint(1,min(len(allp),16)))
    M=rows(tree,H); v=abs(f(M,(1<<(n-1))-1)); r=rank(M)
    B=float(la)**r*float(xi)**len(H)*float(ze)**(n-1); assert v<=B+1e-9; assert v<=2**(eta*r+gam*len(H))+1e-9; worst=max(worst,v/B)
print('random pictures',N,'largest ratio f/Phi',worst)
# complete graph on the leaves of a cubic tree: 2^(r-1)
for l in range(2,8):
    # caterpillar with l leaves
    if l==2: tree=[(0,1)];leaves=[0,1]
    else:
        inner=list(range(l-2)); tree=[(i,i+1) for i in range(l-3)]; nx=l-2; leaves=[]
        for i in inner:
            for _ in range(1+(i==0)+(i==l-3)): tree.append((i,nx)); leaves.append(nx); nx+=1
    H=[(a,b) for a in leaves for b in leaves if a>b]; M=rows(tree,H); print('complete, leaves',l,'rank',rank(M),'|f|',abs(f(M,(1<<len(tree))-1)))
# fans
chi=lambda k:(0,1,-1)[k%3]
for n in range(4,13):
    for a in range(1,n):
        b=n-a; s=lambda i:i-1; l=lambda i:n-1+i   # s_1..s_{n-1} -> 0..n-2 ; leaves n-1..2n-1
        tree=[(s(i),s(i+1)) for i in range(1,n-1)]+[(l(i),s(i)) for i in range(1,n)]+[(l(0),s(1)),(l(n),s(n-1))]
        H=[(l(i),l(i+1)) for i in range(n)]+[(l(n),l(0))]+[(l(a),l(j)) for j in range(n+1) if abs(j-a)>1]
        M=rows(tree,H); v=f(M,(1<<len(tree))-1); assert rank(M)==n and v==(-1)**n*a*b+chi(a)*chi(b),(a,b,v)
print('fans a+b=4..12 agree'); 
# chain of bounds from the stored m-values used in the proof for ranks 11..13
m={(10,15):36,(10,16):47,(10,17):55,(10,18):68,(9,15):34,(9,16):42}; k=fib
b1119=max(89,m[10,17]+m[9,16],2*m[10,16]); b1118=max(m[10,18],m[10,16]+m[9,15],2*m[10,15])
print('m(11,19)<=',b1119,' m(11,18)<=',b1118,' 2m(10,17)=',2*m[10,17],' G1,G2 thresholds for 117:',117-m[10,18],117-55,' m(12,21)<=',max(144,94+m[10,18],2*b1118),' G1 for 189:',189-116)
