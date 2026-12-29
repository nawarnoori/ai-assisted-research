# Formula (17) and the steps of its proof, with my own Temperley-Lieb action on half diagrams (cell modules), exact Laurent polynomials in A.
# W_q = span of the diagrams with q through lines on n points; products that lose through lines are 0.
import itertools
from math import comb
def add(a,b,s=1,e=0):
    for k,c in b.items():
        v=a.get(k+e,0)+s*c
        if v: a[k+e]=v
        else: a.pop(k+e,None)
def half(n,q):  # match[i]=partner or -1 for a through line
    out=[]
    def rec(i,st,m):
        if i==n:
            if len([0 for x in m if x==-1])==q and not st: out.append(tuple(m))
            return
        # open
        rec(i+1,st+[i],m+[None])
        if st: m2=m[:]; j=st[-1]; m2[j]=i; rec(i+1,st[:-1],m2+[j])
        else: rec(i+1,st,m+[-1])
    rec(0,[],[]); return out
def e(i,m):  # returns (new diagram or None, loops)
    a,b=m[i],m[i+1]
    if a==i+1: return m,1
    if a==-1 and b==-1: return None,0
    m=list(m); m[i],m[i+1]=i+1,i
    if a==-1: m[b]=-1
    elif b==-1: m[a]=-1
    else: m[a]=b; m[b]=a
    return tuple(m),0
def sig(i,vec):  # A + A^-1 e_i
    r={}
    for m,p in vec.items():
        add(r.setdefault(m,{}),p,1,1); m2,l=e(i,m)
        if m2 is None: continue
        t=r.setdefault(m2,{})
        if l: add(t,p,-1,1); add(t,p,-1,-3)
        else: add(t,p,1,-1)
    return {m:p for m,p in r.items() if p}
ok=0
for n in range(1,9):
    for q in range(n%2,n+1,2):
        H=half(n,q); assert len(H)==comb(n,(n-q)//2)-(comb(n,(n-q)//2-1) if n>q else 0)
        for m in H:
            v={m:{0:1}}
            for _ in range(n):
                for i in reversed(range(n-1)): v=sig(i,v)
            want={m:{q*(q+2)-3*n:(-1)**(q+n)}}
            assert v==want,(n,q,m,v); ok+=1
print('full twist acts on W_q by (-1)^q A^(q(q+2)) (-A^3)^(-n), n<=8, basis diagrams checked:',ok)
# trace formula: closure of a random word = sum_q trace on W_q times Delta_q, compared with the state sum
import random; random.seed(4)
def closure(w,n):  # state sum: sum over smoothings, loops counted by union-find
    r={}
    for c in itertools.product((0,1),repeat=len(w)):
        par=list(range(n*(len(w)+1)))
        def f(x):
            while par[x]!=x: x=par[x]
            return x
        ex=0
        for k,(g,s) in enumerate(zip(w,c)):
            i=abs(g)-1; sg=1 if g>0 else -1; ex+=sg*(1 if s==0 else -1)
            pr=[(k*n+x,(k+1)*n+x) for x in range(n) if x not in (i,i+1) or s==0]
            if s: pr+=[(k*n+i,k*n+i+1),((k+1)*n+i,(k+1)*n+i+1)]
            for a,b in pr: par[f(a)]=f(b)
        for x in range(n): par[f(len(w)*n+x)]=f(x)
        l=len({f(x) for x in range(len(par))}); p={ex:1}
        for _ in range(l): z={}; add(z,p,-1,2); add(z,p,-1,-2); p=z
        add(r,p)
    return r
def sigi(i,vec):
    r={}
    for m,p in vec.items():
        add(r.setdefault(m,{}),p,1,-1); m2,l=e(i,m)
        if m2 is None: continue
        t=r.setdefault(m2,{})
        if l: add(t,p,-1,3); add(t,p,-1,-1)
        else: add(t,p,1,1)
    return {m:p for m,p in r.items() if p}
cnt=0
for _ in range(150):
    n=random.randrange(2,6); w=[random.choice((1,-1))*random.randrange(1,n) for _ in range(random.randrange(0,9))]; s={}
    for q in range(n%2,n+1,2):
        for m in half(n,q):
            v={m:{0:1}}
            for g in reversed(w): v=(sig if g>0 else sigi)(abs(g)-1,v)
            for l in range(q+1): add(s,v.get(m,{}),(-1)**q,2*q-4*l)
    assert s==closure(w,n),(n,w); cnt+=1
print('trace formula for the closure: random braid words agreeing with the state sum:',cnt)
