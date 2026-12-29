"""Independent test of Lemma A of M3: string links as two-strand tangle diagrams with extra maxima and minima, stacked and reflected as diagrams."""
from M2_steps import *
D=6
def tangle():
    while True:
        T=[];w=2
        for _ in range(rnd.randint(1,2)):
            T.append(('u',rnd.randint(0,w)));w+=2
            if w==4 and rnd.random()<.3: T+=[(rnd.choice('+-'),rnd.randint(0,w-2)) for _ in range(3)];T.append(('u',rnd.randint(0,w)));w+=2
            T+=[(rnd.choice('+-'),rnd.randint(0,w-2)) for _ in range(rnd.randint(4,11))]
            while w>2: T.append(('n',rnd.randint(0,w-2)));w-=2
        cl=close(T);c,comp,_,_=trace(cl)
        if c==2 and comp[0]!=comp[2] and link_data(cl)[2][0][1]==0 and pure2(cl): return T
def close(T): return [('u',0),('u',1)]+T+[('n',1),('n',0)]
def pure2(cl):                                   # the strand that starts at the bottom at place 0 has to end at the top at place 0
    c,comp,d,_=trace(cl);return d[0]==d[0] and comp[1]==comp[0] and comp[3]==comp[2]
def bar(T): return [({'u':'n','n':'u','+':'-','-':'+'}[k],a) for k,a in reversed(T)]
def L(T): return longs(close(T),(0,2),D)
def parts(l): return [[deg(x,k) for x in l] for k in range(1,7)]
def lin(*t):
    r=Counter()
    for c,p in t:
        for w,x in p.items(): r[w]+=c*x
    return {w:x for w,x in r.items() if x}
def inD(A,B): return lin((1,br(X[0],A)),(1,br(X[1],B)))=={}
rnd=random.Random(2027);N=Counter();omega=None;pool=[]
while omega is None or len(pool)<3000:
    T=tangle();l,okp=L(T);assert okp;p=parts(l);m=p[2][1].get((0,0,1),0)
    if m==1 and omega is None: omega=(T,p)
    pool.append((T,l,p,m))
for T,l,p,m in pool:
    N['string links']+=1;N['m != 0']+=(m!=0);N['4 | m, m != 0']+=(m%4==0 and m!=0);N['degree 1, 2 vanish']+=(p[0]==[{},{}]==p[1])
    N['(i)']+=all(p[k][i]==lin((m,omega[1][k][i])) for k in (2,3) for i in (0,1))
    P,R=[lin((1,p[4][i]),(-m,omega[1][4][i])) for i in (0,1)]
    N['(ii)']+=(isLie(P,5) and isLie(R,5) and inD(P,R));N['(P,Q) != 0']+=(P!={} or R!={})
    N['A_4 not Lie']+=(not isLie(p[3][0],4))
    if m%4==0:
        s=sum(x for w,x in p[4][0].items() if w[-1]==1);e=p[4][1].get((1,0,0,0,0),0)+p[4][0].get((0,1,1,1,1),0);N['4 | m']+=1;N['(5) holds']+=((s-e)%2==0);N['4 | m, eps1+eps2 odd']+=(e%2)
for _ in range(400):
    a,b=rnd.sample(pool,2);l,okp=L(a[0]+b[0]);p=parts(l);N['pairs stacked']+=1
    N['additive in degree 3,4,5']+=all(p[k][i]==lin((1,a[2][k][i]),(1,b[2][k][i])) for k in (2,3,4) for i in (0,1))
    N['additive in degree 6 too']+=all(p[5][i]==lin((1,a[2][5][i]),(1,b[2][5][i])) for i in (0,1))
    q=parts(L(bar(a[0]))[0]);N['bar gives the negative']+=all(q[k][i]==lin((-1,a[2][k][i])) for k in (2,3,4) for i in (0,1))
    N['s*bar(s) has trivial longitudes to degree 6']+=(parts(L(a[0]+bar(a[0]))[0])==[[{},{}]]*6)
print(dict(N))
