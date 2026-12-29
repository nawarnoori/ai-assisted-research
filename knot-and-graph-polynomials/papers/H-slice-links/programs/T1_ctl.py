"""Random closed 3-, 4-, 5-braids with 2 components (some 3) and all linking numbers 0. argv: seed count"""
import sys,random
rnd=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); q=0; seen=set()
while q<N:
    n=rnd.choice([3,3,4,4,5]); w=[rnd.choice([1,-1])*rnd.randint(1,n-1) for _ in range(rnd.randint(8,18))]
    r=[]
    for x in w:
        if r and r[-1]==-x: r.pop()
        else: r.append(x)
    w=r
    if len(w)<7: continue
    p=list(range(n)); X=[]
    for l in w: i=abs(l)-1; X.append((p[i],p[i+1],l)); p[i],p[i+1]=p[i+1],p[i]
    c=[-1]*n; m=0
    for i in range(n):
        if c[i]<0:
            j=i
            while c[j]<0: c[j]=m; j=p[j]
            m+=1
    if m not in(2,3): continue
    lk={}
    for a,b,l in X:
        if c[a]!=c[b]: k=frozenset((c[a],c[b])); lk[k]=lk.get(k,0)+(1 if l>0 else -1)
    if any(lk.values()) or tuple(w) in seen: continue
    seen.add(tuple(w)); q+=1
    print('c%s_%d:%s'%(sys.argv[1],q,','.join(map(str,w))),*['u %d'%i for i in range(n)],*[('+' if l>0 else '-')+' %d'%(abs(l)-1) for l in w],*['n %d'%i for i in reversed(range(n))])
