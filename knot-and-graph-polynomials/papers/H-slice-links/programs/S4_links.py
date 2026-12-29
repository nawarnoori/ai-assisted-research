"""Recomputation of the counterexamples from the referee's diagrams (S2_refute.links: events u i / n i / + i / - i), own code.
For each link: components, crossings, linking numbers, exact Kauffman bracket (order at t=-1, leading coefficient),
and the MULTIVARIABLE Alexander nullity (arcs - rank - 1), exactly if --exact:
all minors of size arcs-mu+1 are zero as polynomials in t_1..t_mu.  Proof by evaluation modulo P=2^61-1 on a grid:
the degree of a minor in t_j is at most d_j = number of crossings at which component j occurs, so a grid with d_j+1 values
in each variable decides whether it is zero modulo P; and every row has the l1-norm 4, so the coefficients are at most
4^(size) < P (checked by the program), and zero modulo P means zero."""
import sys,itertools,random,time
from collections import defaultdict
src=open('S1_verify_pd.py').read().split("def alexander")[0]; exec(src)      # padd, pmul, bracket, order_and_leading (own, S1)
def diagram_events(ev):
    par={};c=[0]
    def new(): c[0]+=1; par[c[0]]=c[0]; return c[0]
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    cur=[];X=[]
    for t,i in ev:
        if t=='u': e=new(); cur[i:i]=[e,e]
        elif t=='n':
            a,b=f(cur[i]),f(cur[i+1]); assert a!=b,'closed curve without crossing'; par[a]=b; del cur[i:i+2]
        else:
            bl,br=cur[i],cur[i+1]; tl,tr=new(),new()
            X.append([br,tr,tl,bl] if t=='+' else [bl,br,tr,tl]); cur[i],cur[i+1]=tl,tr
    assert not cur
    return [[f(e) for e in x] for x in X]
def structure(X):
    ends=defaultdict(list)
    for ci,x in enumerate(X):
        for k,e in enumerate(x): ends[e].append((ci,k))
    assert all(len(v)==2 for v in ends.values())
    comp={};into={};m=0
    for e0 in ends:
        if e0 in comp: continue
        e=e0;out=ends[e][1]
        while e not in comp:
            comp[e]=m;into[e]=out;ci,k=out;k2=(k+2)%4;e=X[ci][k2];a,b=ends[e];out=b if a==(ci,k2) else a
        m+=1
    par={e:e for e in ends}
    def f(e):
        while par[e]!=e: e=par[e]
        return e
    for x in X: par[f(x[1])]=f(x[3])
    arcs=sorted({f(e) for e in ends}); idx={a:i for i,a in enumerate(arcs)}
    rel=[];lk=[[0]*m for _ in range(m)];deg=[0]*m
    for ci,x in enumerate(X):
        over1=into[x[1]]==(ci,1)                 # over strand runs from position 1 to 3
        under0=into[x[0]]==(ci,0)                # under strand runs from position 0 to 2
        Lft,Rgt=(x[0],x[2]) if over1 else (x[2],x[0])
        o,c=comp[x[1]],comp[x[0]]
        rel.append((idx[f(Lft)],idx[f(Rgt)],idx[f(x[1])],o,c,Rgt==(x[0] if under0 else x[2])))
        s=1 if over1==under0 else -1
        lk[o][c]+=s
        if o!=c: lk[c][o]+=s
        for j in {o,c}: deg[j]+=1
    return m,len(arcs),rel,lk,deg
def rank(rel,t):
    piv={};rk=0
    for L,R,O,o,c,_ in rel:
        r={}
        for a,v in ((L,1),(R,-t[o]),(O,t[c]-1)):          # x_L x_O = x_O x_R
            r[a]=(r.get(a,0)+v)%P
        r={k:v for k,v in r.items() if v}
        while r:
            k=min(r)
            if k not in piv:
                iv=pow(r[k],P-2,P);piv[k]={a:v*iv%P for a,v in r.items()};rk+=1;break
            g=r[k]
            for a,v in piv[k].items():
                z=(r.get(a,0)-g*v)%P
                if z: r[a]=z
                else: r.pop(a,None)
    return rk
if __name__=='__main__':
    want=sys.argv[1].split(','); exact='--exact' in sys.argv; rnd=random.Random(1)
    for line in open('S2_refute.links'):
        f=line.split()
        if f[0] not in want: continue
        ev=[(f[i],int(f[i+1])) for i in range(1,len(f),2)]; X=diagram_events(ev); m,na,rel,lk,deg=structure(X)
        o,lead,_=order_and_leading(bracket(X))
        nul=[na-rank(rel,[rnd.randrange(2,P) for _ in range(m)])-1 for _ in range(3)]
        print(f[0],'components',m,'crossings',len(X),'all linking numbers 0:',all(lk[i][j]==0 for i in range(m) for j in range(i)),
          '| order',o,'|leading coefficient|',lead,'| nullity at random points',nul,flush=True)
        if exact:
            size=na-m+1; assert 4**size<P,'coefficient bound fails'; t0=time.time(); worst=0; k=0
            for t in itertools.product(*[range(2,d+3) for d in deg]):
                worst=max(worst,rank(rel,t)); k+=1
                if worst>=size: break
            print('   arcs',na,'crossings per component',deg,'grid points',k,'largest rank',worst,
              '=> multivariable nullity >=',na-worst-1,'(exact), maximal value',m-1,'; seconds',round(time.time()-t0),flush=True)
