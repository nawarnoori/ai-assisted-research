"""The identities (2) of U1_jones.py with the odd gaps shaded, and the coefficient statement for arbitrary unit weights modulo a prime power."""
import random,re
src=open(__file__.replace("U1_shading","U1_jones")).read()
src=src[:src.index("ok=0;ds=")]+src[src.index("P=(1<<61)-1"):src.index("good=0")]
exec(src)
def regions1(n,word):
    cnt=[word.count(i) for i in range(n+1)];off={};k=0
    for i in range(1,n+1,2): off[i]=k;k+=max(1,cnt[i])
    cur=[0]*(n+1);E=[]
    for i in word:
        if i%2: a=off[i]+cur[i];cur[i]=(cur[i]+1)%cnt[i];E.append((a,off[i]+cur[i]))
        else: E.append((off[i-1]+cur[i-1],off[i+1]+cur[i+1]))
    return k,E
good=0;inv=lambda z:pow(z,-1,P)
while good<200:
    n=random.choice([3,5,2,4,6]);word=[random.randint(1,n-1) for _ in range(random.randint(n-1,13))]
    if not usable(n,word): continue
    if n%2==0:   # gap n is unshaded, gap n-1 shaded: no crossing of an even gap reaches n+1
        pass
    k,ed=regions1(n,word);r=k-1;t=random.randrange(2,P);X=t+1
    W=[random.randrange(1,P) for _ in word]
    g=[inv(t*w%P) if i%2 else w for w,i in zip(W,word)]
    pr=1
    for w,i in zip(W,word):
        if i%2: pr=pr*w%P
    S=sum(i%2 for i in word)
    F=sum(v*pow(inv(t),c,P)*pow(X,c+m,P) for (c,m),v in graph_N(k,ed,W).items())%P
    e=n-1+r-S;assert e%2==0
    assert (trace(n,word,g,t)*pr-pow(t,e//2,P)*F)%P==0
    W=[random.choice([1,-1]) for _ in word]
    assert nt(snf(laplacian(k,ed,W)))==nt(snf(Nmat(burau0(n,word,[-w if i%2 else w for w,i in zip(W,word)]),n)))
    good+=1
print("odd gaps shaded, checked:",good)
