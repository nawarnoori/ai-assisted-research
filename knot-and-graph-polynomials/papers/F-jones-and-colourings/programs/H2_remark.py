# Remark after Theorem P (nullity 2j: c_j = +-|Tors H| * top coefficient), nullity 2, exact integers with sympy-free code
import itertools,random,sys
from fractions import Fraction as Fr
random.seed(3)
def act(y,l):
    y=list(y); i=abs(l)-1; a,b=y[i],y[i+1]; y[i],y[i+1]=(2*a-b,a) if l>0 else (b,2*b-a); return y
def run(w,y):
    for l in reversed(w): y=act(y,l)
    return y
def smith(A):       # returns |product of nonzero invariant factors|, nullity, integer kernel basis (columns)
    r=len(A); A=[row[:] for row in A]; V=[[int(i==j) for j in range(r)] for i in range(r)]; s=0; pr=1
    while s<r:
        nz=[(abs(A[i][j]),i,j) for i in range(s,r) for j in range(s,r) if A[i][j]]
        if not nz: break
        _,i,j=min(nz); A[s],A[i]=A[i],A[s]
        for M in (A,V):
            for R in M: R[s],R[j]=R[j],R[s]
        done=True
        for i in range(s+1,r):
            f=A[i][s]//A[s][s]
            if f: A[i]=[x-f*y for x,y in zip(A[i],A[s])]
            done&=A[i][s]==0
        for j in range(s+1,r):
            f=A[s][j]//A[s][s]
            if f:
                for M in (A,V):
                    for R in M: R[j]-=f*R[s]
            done&=A[s][j]==0
        if done: pr*=abs(A[s][s]); s+=1
    return pr,r-s,[[V[i][j] for i in range(r)] for j in range(s,r)]
def reg(y):
    a=[0]
    for v in y: a.append(v-a[-1])
    return a
def fr(a): return [a[i]+a[i+1] for i in range(len(a)-1)]
def Q(w,a,b,c,d):
    s=0
    for l in w:
        r=abs(l); p,q=reg(a),reg(b); s+=(1 if l>0 else -1)*((p[r-1]-p[r])*(q[r]-q[r+1])-(p[r]-p[r+1])*(q[r-1]-q[r]))*(c[r-1]*d[r]-c[r]*d[r-1]); a,b,c,d=[act(z,-l) for z in (a,b,c,d)]
    return s
def V1(w,n):        # c_0, c_1 exactly
    out=[0,0]
    for k in range(n):
        for A in itertools.combinations(range(n),k):
            if 0 in A: continue
            v={A:(1,0)}
            for l in reversed(w):
                i=abs(l)-1; nv={}
                for B,(p,q) in v.items():
                    x,y=i in B,i+1 in B
                    def ad(C,u,z):
                        o=nv.get(C,(0,0)); nv[C]=(o[0]+u,o[1]+z)
                    ad(B,p,q)
                    if x==y: continue
                    C1=tuple(sorted(set(B)-{i,i+1}|{i})); C2=tuple(sorted(set(B)-{i,i+1}|{i+1}))
                    if l>0: u,z=(-p,p-q) if x else (p,q)         # h
                    else: u,z=(p,q) if x else (-p,-p-q)          # t^-1 h
                    ad(C1,-u,-z); ad(C2,-u,-z)
                v={B:t for B,t in nv.items() if t!=(0,0)}
            p,q=v.get(A,(0,0))
            for _ in range(k): p,q=-p,p-q
            out[0]+=p; out[1]+=q
    return out
good=tot=0; nz=0; ex=[]
words=[(5,[1,2,3]*4+[4])]     # T(4,4), stabilised
while len(words)<400:
    n=5; w=[random.choice([1,-1])*random.randint(1,4) for _ in range(random.randint(8,30))]
    if random.random()<.5: g=[random.choice([1,-1])*random.randint(1,4) for _ in range(5)]; w+=g+[1,2,3,4]*10+[-a for a in reversed(g)]
    A=[[0]*4 for _ in range(4)]
    for k in range(4):
        y=[0]*5; y[k]=y[k+1]=1; a=reg(run(w,y))
        for j in range(4): A[j][k]=a[j+1]-(j==k)
    if smith(A)[1]==2: words.append((n,w))
for n,w in words:
    A=[[0]*(n-1) for _ in range(n-1)]
    for k in range(n-1):
        y=[0]*n; y[k]=y[k+1]=1; a=reg(run(w,y))
        for j in range(n-1): A[j][k]=a[j+1]-(j==k)
    T,nu,K=smith(A)
    if nu!=2: continue
    k=[fr([0]+v+[0]) for v in K]; q=Q(w,k[0],k[1],k[0],k[1]); c=V1(w,n); tot+=1; good+=c[0]==0 and abs(c[1])==abs(T*q); nz+=q!=0
    if len(ex)<1: ex.append((w,'|Tors|',T,'Q',q,'c0,c1',c))
print('T(4,4):',ex[0]); print('nullity 2: c_0=0 and |c_1| = |Tors H|*|Q(12;12)|:',good,'of',tot,'; Q not 0 in',nz)
