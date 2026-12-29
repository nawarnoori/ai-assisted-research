"""(1) V_L(t) = (-1)^w t^((E-2r+3w)/4) T_G(-t,-1/t) for closures of alternating braid words; V from the
Kauffman bracket (planar matchings), T_G from the rank generating function, H from Fox colourings.
(2) The three identities used in the proof for planar graphs, on random weighted closed braids (not alternating)."""
import random
from collections import defaultdict
from math import comb
from U1_lib import *
from U1_first import check
random.seed(3)
def regions(n,word):
    """word: list of i (1..n-1). Returns (#shaded regions, list of (end,end,gap) per crossing); gaps 0..n, even ones shaded."""
    cnt=[word.count(i) for i in range(n+1)]; off={};k=0
    for i in range(0,n+1,2): off[i]=k;k+=max(1,cnt[i])
    cur=[0]*(n+1);E=[]
    for i in word:
        if i%2==0:
            a=off[i]+cur[i];cur[i]=(cur[i]+1)%cnt[i];E.append((a,off[i]+cur[i],i))
        else: E.append((off[i-1]+cur[i-1],off[i+1]+cur[i+1] if i+1<=n else None,i))
    return k,E
def usable(n,word):   # an unshaded gap i has both neighbours in 0..n
    return all(word.count(i)>0 for i in range(1,n))
def bracket(n,word,sgn):
    """<closure>/delta as {A-exponent: coeff}; matchings of points 0..n-1 (bottom), n..2n-1 (top)."""
    st={tuple([n+i for i in range(n)]+list(range(n))):{0:1}}
    def dmul(p):
        q=defaultdict(int)
        for e,c in p.items(): q[e+2]-=c;q[e-2]-=c
        return q
    for i,s in zip(word,sgn):
        a,b=n+i-1,n+i; new=defaultdict(lambda:defaultdict(int))
        for m,p in st.items():
            for e,c in p.items(): new[m][e+s]+=c
            l=list(m)
            if l[a]==b: q=dmul(p)
            else:
                x,y=l[a],l[b];l[x]=y;l[y]=x;l[a]=b;l[b]=a;q=p
            for e,c in q.items(): new[tuple(l)][e-s]+=c
        st=new
    out=defaultdict(int)
    for m,p in st.items():
        seen=set();loops=0
        for z in range(2*n):
            if z in seen: continue
            loops+=1
            while z not in seen:
                seen.add(z);y=m[z];seen.add(y);z=(y+n)%(2*n)
        q=p
        for _ in range(loops-1): q=dmul(q)
        for e,c in q.items(): out[e]+=c
    return {e:c for e,c in out.items() if c}
def burau0(n,word,g):  # y -> y + g (y_{i+1}-y_i)(e_i+e_{i+1})
    B=[[int(i==j) for j in range(n)] for i in range(n)]
    for i,x in zip(word,g):
        d=[B[i][k]-B[i-1][k] for k in range(n)]
        B[i-1]=[u+x*v for u,v in zip(B[i-1],d)];B[i]=[u+x*v for u,v in zip(B[i],d)]
    return B
def Nmat(B,n): return [[int(i==j)-B[i][j] for j in range(1,n)] for i in range(1,n)]
nt=lambda h:[x for x in h if x!=1]
ok=0;ds=defaultdict(int);seen=set();tried=0
while ok<600:
    n=random.randint(2,6);base=[random.randint(1,n-1) for _ in range(random.randint(n-1,8))]
    word=base*random.choice([1,1,2,3,4])
    if not usable(n,word) or len(word)>26: continue
    s=[1 if i%2==0 else -1 for i in word]
    k,E=regions(n,word);ed=[(a,b) for a,b,_ in E]
    if (k,tuple(ed)) in seen: continue
    seen.add((k,tuple(ed)))
    w=sum(s);r=k-1;N=graph_N(k,ed,[1]*len(ed))
    T=defaultdict(int)      # T(-t,-1/t), x-1=-(t+1), y-1=-(t+1)/t
    for (c,m),v in N.items():
        for j in range(c+m+1): T[j-m]+=(-1)**(c+m)*v*comb(c+m,j)
    rhs={4*e+len(ed)-2*r+3*w:(-1)**w*v for e,v in T.items() if v}   # exponent of t, times 4
    V={-(e-3*w):(-1)**w*v for e,v in bracket(n,word,s).items()}       # A^e = t^(-e/4)
    assert V==rhs,(n,word,V,rhs)
    h=snf(laplacian(k,ed,[1]*len(ed)));hN=snf(Nmat(burau0(n,word,[-x for x in s]),n))
    assert nt(h)==nt(hN),(h,hN)
    two,hyp,C=check(N,h);assert not two and not hyp
    ok+=1;ds[(fitt(h,2)!=1,fitt(h,4)!=1)]+=1
print("(1) alternating diagrams checked:",ok,"by (Fitt_2!=1, Fitt_4!=1):",dict(ds))
# (2) trace identity in a prime field, and cokernels
P=(1<<61)-1
def trace(n,word,g,t):
    tot=0;w=lambda:0
    vec={}
    for A in range(0,1<<n,2):
        v={A:1}
        for i,x in zip(word,g):
            a,b=1<<(i-1),1<<i;u=defaultdict(int)
            for S,c in v.items():
                u[S]+=c
                if bool(S&a)!=bool(S&b):
                    f=c*x*(t if S&a else 1)%P;R=S&~a&~b
                    u[R|a]+=f;u[R|b]+=f
            v={S:c%P for S,c in u.items()}
        tot+=pow(t,bin(A).count("1"),P)*v.get(A,0)
    return tot%P
good=0
for _ in range(300):
    n=random.randint(2,6);word=[random.randint(1,n-1) for _ in range(random.randint(n-1,14))]
    if not usable(n,word): continue
    k,E=regions(n,word);ed=[(a,b) for a,b,_ in E];r=k-1;t=random.randrange(2,P);X=t+1
    W=[random.randrange(1,P) for _ in word];inv=lambda z:pow(z,-1,P)
    g=[w if i%2 else inv(t*w%P) for w,i in zip(W,word)]
    S=sum(i%2==0 for i in word);pr=1
    for w,i in zip(W,word):
        if i%2==0: pr=pr*w%P
    F=sum(v*pow(inv(t),c,P)*pow(X,c+m,P) for (c,m),v in graph_N(k,ed,W).items())%P
    e=n-1+r-S;assert e%2==0
    assert (trace(n,word,g,t)*pr-pow(t,e//2,P)*F)%P==0
    W=[random.choice([1,-1]) for _ in word]
    assert nt(snf(laplacian(k,ed,W)))==nt(snf(Nmat(burau0(n,word,[w if i%2 else -w for w,i in zip(W,word)]),n)))
    good+=1
print("(2) weighted closed braids checked (trace identity in F_P, cokernel for weights +-1):",good)
