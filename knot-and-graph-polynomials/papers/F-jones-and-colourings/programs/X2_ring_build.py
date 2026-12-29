"""Ring links M_j as explicit braids for every j>=3, with W_v = P_v+P_(v+1) exactly modulo 9, as in the proof of Prop. 7.
P_v has the symplectic basis a_v=w_1+w_3+...+w_(2v-1), b_v=w_(2v).
The chain a_v, b_v, w_(2v+1), b_(v+1), a_(v+1) satisfies the braid relations, and the half twist in its five
transvections maps the i-th vector to +-(6-i)-th, so it exchanges P_v and P_(v+1).
usage: python3 X2_ring_build.py j outfile"""
import sys
j=int(sys.argv[1]); n=2*j+1
def vec(*I):
    y=[0]*n
    for i in I: y[i-1]+=1; y[i]+=1
    return tuple(y)
def act(g,y):
    i=abs(g)-1; y=list(y); a,b=y[i],y[i+1]; y[i],y[i+1]=((2*a-b)%9,a) if g>0 else (b,(2*b-a)%9); return tuple(y)
def run(W,y):
    for g in W: y=act(g,y)
    return y
inv=lambda W:[-g for g in reversed(W)]
neg=lambda y:tuple(-a%9 for a in y)
def red(W):
    s=[]
    for x in W:
        if s and s[-1]==-x: s.pop()
        else: s.append(x)
    return s
a=lambda v:vec(*range(1,2*v,2)); b=lambda v:vec(2*v)
def bfs(x,y,gens):                 # word taking x to +-y
    P={x:None}; f=[x]
    while f:
        new=[]
        for u in f:
            for g in gens:
                z=act(g,u)
                if z in P: continue
                P[z]=(g,u); new.append(z)
                if z in(y,neg(y)):
                    r=[]
                    while P[z] is not None: g,z=P[z]; r.append(g)
                    return r[::-1]
        f=new
    raise Exception("not found")
q={1:[]}                           # q[v](w_1)=+-a_v
for v in range(2,j+1): q[v]=q[v-1]+bfs(a(v-1),a(v),[s*i for i in range(max(1,2*v-4),2*v+1) for s in(1,-1)])
Ta=lambda v:red(inv(q[v])+[1]+q[v])
def swap(v):
    X=[Ta(v),[2*v],[2*v+1],[2*v+2],Ta(v+1)]
    return red(sum((X[i] for m in range(5,0,-1) for i in range(m)),[]))
import itertools
def coords(y,frame):               # coordinates in the basis (a_i,b_i) through the form
    c=[];p=0
    for k in range(n-1): p=y[k]-p; c.append(p)
    return c
def form(x,y):
    s,t=coords(x,0),coords(y,0); return sum(s[i]*t[i+1]-s[i+1]*t[i] for i in range(n-2))%9
def planes(g):                     # the set of planes that carry g(P_1+P_2); g(P_1+P_2) lies in their sum
    S=set()
    for x in (a(1),b(1),a(2),b(2)):
        y=run(g,x)
        for v in range(1,j+1):
            if form(y,a(v)) or form(y,b(v)): S.add(v)
    return S
s={v:swap(v) for v in range(1,j)}
g=[]; G=[g]
for v in range(1,j-1): g=red(g+s[v+1]+s[v]); G.append(g)
g=[]
for v in range(2,j): g=red(g+s[v])
G.append(g)
c=[1,2,3,4]*10; W=[]
for v,g in enumerate(G,1):
    assert planes(g)=={v,v%j+1}   # a rank 4 unimodular submodule inside P_v+P_(v+1) is equal to it
    W+=inv(g)+c+g
W=red(W)
open(sys.argv[2],"w").write("%d %d %s\n"%(n,len(W)," ".join(map(str,W))))
print("j=%d strands=%d crossings=%d; submodules are P_v+P_(v+1) modulo 9: True"%(j,n,len(W)))
