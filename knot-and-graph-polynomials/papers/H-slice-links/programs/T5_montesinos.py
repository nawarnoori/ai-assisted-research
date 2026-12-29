"""Pretzel links P(p1,...,pr) with sum 1/p_i = 0 and two components.
The double branched cover is the Seifert manifold over S^2 with fibres of order |p_i| and Euler number 0,
so by hand: Delta(T) = |Tors| normalised form of c * (T^a-1)^(r-2) (T-1)^2 / prod (T^(a/|p_i|)-1), a = lcm.
Checks Lemma 4 (value and scale), Lemma 5, Lemma 6, and the equivalence in Proposition 7 without using them."""
from T5_lib import *
from fractions import Fraction as Q
from math import lcm,prod
import itertools,collections
def pretzel(ps):
    r=len(ps);ev=[('u',0)]+[('u',1+2*i) for i in range(r-1)]
    for i,p in enumerate(ps): ev+=[('+' if p>0 else '-',2*i)]*abs(p)
    return ev+[('n',1+2*i) for i in reversed(range(r-1))]+[('n',0)]
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
def quo(p,n):                               # divide by T^n-1
    p=list(p);q=[0]*(len(p)-n)
    for k in range(len(p)-1,n-1,-1): q[k-n]=p[k];p[k-n]+=p[k];p[k]=0
    assert not any(p);return q
def delta(ps):
    a=lcm(*map(abs,ps));num=[1]
    for n in [a]*(len(ps)-2)+[1,1]: num=mul(num,[-1]+[0]*(n-1)+[1])
    for p in ps: num=quo(num,a//abs(p))
    return num
cases=set()
for r,B in ((3,30),(4,12),(5,8),(6,6)):
    vals=[s*n for n in range(1,B+1) for s in (1,-1)]
    for c in itertools.combinations_with_replacement(vals,r-1):
        s=sum(Q(1,x) for x in c)
        if s==0: continue
        l=-1/s
        if l.denominator==1 and abs(l)<=40:
            ps=tuple(sorted(c+(int(l),)));cases.add(ps)
good=[]
for ps in sorted(cases):
    if sum(map(abs,ps))>75: continue
    ev=pretzel(ps)
    if trace(ev)[0]==2: good.append((ps,ev))
print('two-component pretzel links with Euler number 0:',len(good))
cnt=collections.Counter();show=0
for k in range(0,len(good),100):
    part=good[k:k+100]
    for (ps,ev),r in zip(part,analyse([e for _,e in part])):
        D=delta(ps);n=len(D)-1;assert D==D[::-1] and n%2==0;h=n//2
        d1=sum(D);tors=prod(map(abs,ps))//lcm(*map(abs,ps))**2 if prod(map(abs,ps))%lcm(*map(abs,ps))**2==0 else None
        assert d1>0 and d1==tors,(ps,d1,tors)
        dd=sum(c*(j-h)*(j-h-1) for j,c in enumerate(D));di=sum(c*(1,0,-1,0)[(j-h)%4] for j,c in enumerate(D));dm=sum(c*(-1)**(j-h) for j,c in enumerate(D))
        w=r[(0,1)];v=r[(0,)]*r[(1,)];lk=link_data(ev)[2][0][1]
        cnt['links']+=1;cnt['Lemma 4 ok']+=(abs(w)==abs(d1-6*dd));cnt['Delta not constant']+=(dd!=0);cnt['Lemma 5 ok']+=(abs(dm)==abs(v) and dm%2==1)
        cnt['Lemma 6 ok']+=((d1-6*dd-dm+4*(d1-di))%32==0)
        if lk==0:
            c32=(w-v)%32==0;crit=(d1-di)%8==0
            cnt['lk 0']+=1;cnt['lk 0, W=prod mod 16']+=((w-v)%16==0);cnt['lk 0, equivalence of Prop 7 ok']+=(c32==crit);cnt['lk 0, fail mod 32']+=(not c32)
            if not c32 and show<8: show+=1;print('lk 0 and not congruent mod 32:',ps,'W',w,'prod',v,'Delta(1)',d1,'Delta(i)',di)
print(dict(cnt))
