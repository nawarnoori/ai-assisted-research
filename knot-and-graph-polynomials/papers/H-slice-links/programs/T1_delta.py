"""Reads the minors of T1_delta (argv 1) and W-values of T1_w (argv 2). Delta = gcd of the minors in Z[T], divided by all factors T-1.
Tests: Delta symmetric; |W(-1)| = |Delta(1)-6 Delta''(1)|; |Delta(-1)| = |V1 V2|; Delta(1)-Delta(i) mod 8 against W-V1V2 mod 32; Delta = c F^2 with F symmetric?"""
import sys
from math import gcd
from collections import Counter
P=(1<<61)-1
def trim(a):
    a=a[:]
    while a and a[-1]==0: a.pop()
    i=0
    while i<len(a) and a[i]==0: i+=1
    return a[i:]
def gcdp(a,b):
    a=trim([x%P for x in a]); b=trim([x%P for x in b])
    while b:
        iv=pow(b[-1],P-2,P)
        while len(a)>=len(b):
            q=a[-1]*iv%P; d=len(a)-len(b)
            if q:
                for i,x in enumerate(b): a[i+d]=(a[i+d]-q*x)%P
            a.pop()
        while a and a[-1]==0: a.pop()
        a,b=b,a
    iv=pow(a[-1],P-2,P); return [x*iv%P for x in a]
def rec(a):       # monic mod P -> primitive integer
    den=1
    for x in a:
        r0,r1,s0,s1=P,x*den%P,0,1
        while r1>10**9: q=r0//r1; r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
        if abs(s1)>10**8: return None
        den*=abs(s1)
    r=[(x*den)%P for x in a]; r=[x-P if x>P//2 else x for x in r]; g=0
    for x in r: g=gcd(g,x)
    return [x//g for x in r]
def ev(a,z): 
    r=0
    for x in reversed(a): r=r*z+x
    return r
def psqrt(a):     # a integer coefficients, returns F with F^2=a or None (exact)
    from fractions import Fraction as Q; from math import isqrt
    if a[0]<=0 or isqrt(a[0])**2!=a[0] or len(a)%2==0: return None
    n=len(a)//2; f=[Q(isqrt(a[0]))]
    for k in range(1,n+1): f.append((a[k]-sum(f[i]*f[k-i] for i in range(1,k)))/(2*f[0]))
    for k in range(len(a)):
        if sum(f[i]*f[k-i] for i in range(max(0,k-n),min(n,k)+1))!=a[k]: return None
    return f
W={}
for l in open(sys.argv[2]):
    h,v=l.split('|'); t=h.split()
    if t[2]=='2': W[t[0]]={k:(None if 'pole' in x else int(x)) for k,x in (y.split(':') for y in v.split())}
C=Counter(); cur=None; ex={}; shown=0
for l in open(sys.argv[1]):
    if l[0]=='M' and l[1]==' ': cur[1].append(list(map(int,l.split()[1:])));continue
    if l[0]!='.':
        a=l.split(); cur=(a[0],[]); 
        if a[1]=='skip': C['skip '+a[2]]+=1; cur=None
        continue
    if cur is None: continue
    tag,M=cur; C['links']+=1; M=[trim(m) for m in M]; M=[m for m in M if m]
    if not M: C['all minors 0']+=1; continue
    cont=0
    for m in M:
        for x in m: cont=gcd(cont,x)
    g=M[0]
    for m in M[1:]: g=gcdp(g,m)
    g=gcdp(g,g); p=rec(g)
    if p is None: C['no reconstruction']+=1; continue
    k=0
    while ev(p,1)==0:
        r=[];c=0
        for x in reversed(p): c+=x; r.append(c)
        assert r[-1]==0; p=r[-2::-1]; k+=1
    D=[cont*x for x in p]
    if ev(D,1)<0: D=[-x for x in D]
    C['T-1 to the power %d'%k]+=1
    if D!=D[::-1] or len(D)%2==0: C['not symmetric']+=1; continue
    h=len(D)//2; al=D[h:]; d1=sum(D); dd=2*sum(j*j*x for j,x in enumerate(al)); dm=al[0]+2*sum((-1)**j*x for j,x in enumerate(al) if j); di=al[0]+2*sum((-1)**(j//2)*x for j,x in enumerate(al) if j and j%2==0)
    w=W[tag]; v=w['0']*w['1']; x=w['01']
    if x is None: C['W has a pole']+=1; continue
    if abs(x)==abs(d1-6*dd): C['formula ok']+=1; s=1 if x==d1-6*dd else -1; C['sign %d'%s]+=1
    else: C['FORMULA FAILS']+=1; ex['f']=(tag,D,x); continue
    C['|D(-1)|=|V1V2| '+str(abs(dm)==abs(v))]+=1; C['D(-1) sign times V1V2 sign times eps = %d'%((1 if dm*v>0 else -1)*s)]+=1
    C['mod32 %s, D(1)=D(i) mod 8 %s'%((x-v)%32==0,(d1-di)%8==0)]+=1
    if len(D)>1: C['Delta not constant']+=1
    f=psqrt(D); C['Delta is a square of an integral F: '+str(f is not None and all(z.denominator==1 for z in f))]+=1
    if len(D)>1 and shown<int(sys.argv[3]) : shown+=1; print(tag,'Delta',al,'W',x,'V1V2',v,'Delta(i)',di)
print(sys.argv[1],dict(C),ex)
