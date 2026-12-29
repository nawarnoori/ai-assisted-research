import sys,collections
M=3**19*5**6*7**5*11
def v(x,p,cap):
    x%=p**cap
    if x==0: return cap
    k=0
    while x%p==0: x//=p;k+=1
    return k
CAP=19
bad=0;st=collections.Counter();ex=[]
for l in sys.stdin:
    lab,cs,hs=l.split('|'); lab=lab.strip(); cs=[int(x) for x in cs.split()]
    e=[] if hs.split()[0]=='-' else [CAP if x=='inf' else int(x) for x in hs.split()[0].split(',')]
    r=len(e); d=sum(x>=1 for x in e)
    if d>=4: st['links d3>=4']+=1
    if d>=4 and sum(x>=2 for x in e)>=3: st['links d3>=4, three or more factors divisible by 9']+=1
    if d%2: st['links d3 odd']+=1
    if CAP in e and d>=2: st['links infinite H']+=1
    for j in range(1,d//2+1):
        P=sum(e[:r-2*j]); st[f'j={j} pairs']+=1
        vc=v(cs[j],3,CAP)
        if P+1>=CAP or CAP in e[:r-2*j]:
            st[f'j={j} bound at cap']+=1
            if vc<CAP: bad+=1; print('FAIL',l)
            continue
        if vc<P+1: bad+=1; print('FAIL',l)
        if P>d-2*j: 
            st[f'j={j} bound stronger than Theorem 1.7']+=1
            if vc==P+1: st[f'j={j} stronger bound attained']+=1
        if vc==P+1: st[f'j={j} attained']+=1
print('failures',bad)
for k in sorted(st): print(k,st[k])
