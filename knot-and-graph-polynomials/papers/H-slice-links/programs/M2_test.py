"""Second, independent test of W(-1) = V1 V2 + 4 mu(1122) mod 32 for two components, lk = 0, V(-1) = 0.
mu is found in two ways: a_3 of the Conway polynomial (crossing changes between the components and the Polyak-Viro formula for a_2),
and the Magnus expansion of the longitudes (T5_milnor.py). Usage: python3 M2_test.py family number seed"""
import sys,os,random,collections
from fractions import Fraction as Q
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from T5_lib import *
from T5_milnor import first,milnor
def gauss(ev):
    """for every component the cyclic list of (crossing, over?), and the signs"""
    c,comp,d,cross=trace(ev);cur=[];nid=0;top={};bot={};by={};sg={}
    for t,(k,a) in enumerate(ev):
        if k=='u': bot[nid]=nid+1;bot[nid+1]=nid;cur[a:a]=[nid,nid+1];nid+=2
        elif k=='n': x,y=cur[a],cur[a+1];top[x]=y;top[y]=x;del cur[a:a+2]
        else:
            x,y=cur[a],cur[a+1];sg[t]=(1 if k=='+' else -1)*d[x]*d[y]
            by.setdefault(x,[]).append((t,k=='+'));by.setdefault(y,[]).append((t,k=='-'));cur[a],cur[a+1]=y,x
    out=[]
    for i in range(c):
        x0=x=min(n for n in comp if comp[n]==i);up=1;g=[]
        while True:
            l=by.get(x,[]);g+=l if up==1 else l[::-1]
            x=top[x] if up==1 else bot[x];up=-up
            if x==x0: break
        out.append(g)
    return out,sg
def a2(g,sg):                                   # Polyak-Viro: pairs met in the order over i, under j, under i, over j
    pos={}
    for p,(c,o) in enumerate(g): pos.setdefault(c,[None,None])[0 if o else 1]=p
    cs=list(pos.items());r=0
    for i,(oi,ui) in cs:
        if oi>ui: continue
        for j,(oj,uj) in cs:
            if j!=i and oi<uj<ui<oj: r+=sg[i]*sg[j]
    return r
def a3(ev):
    """linking number 0: put component 0 above component 1 by crossing changes; each change contributes eps*a_2(smoothing)"""
    (g,h),sg=gauss(ev);g=list(g);h=list(h);sg=dict(sg);tot=0
    for c in [c for c,o in g if not o and any(c==x for x,_ in h)]:
        i=next(p for p,x in enumerate(g) if x[0]==c);j=next(p for p,x in enumerate(h) if x[0]==c)
        tot+=sg[c]*a2(g[i+1:]+g[:i]+h[j+1:]+h[:j],sg)
        sg[c]=-sg[c];g[i]=(c,True);h[j]=(c,False)
    return tot
# algebraic tangles: two strands below, two above. conductance c: a column of p crossings has c=1/p; side by side: sum; one above the other: 1/c adds
def col(p): return ('c',p)
def cond(T):
    if T[0]=='c': return Q(1,T[1]) if T[1] else None
    a,b=cond(T[1]),cond(T[2])
    if a is None or b is None: return None
    if T[0]=='p': return a+b
    return None if a==0 or b==0 or 1/a+1/b==0 else 1/(1/a+1/b)
def draw(T,p):
    if T[0]=='c': return [('+' if T[1]>0 else '-',p)]*abs(T[1])
    if T[0]=='s': return draw(T[1],p)+draw(T[2],p)
    return [('u',p+1)]+draw(T[1],p)+draw(T[2],p+2)+[('n',p+1)]
def size(T): return abs(T[1]) if T[0]=='c' else size(T[1])+size(T[2])
def rational(c,rnd):
    """a rational tangle of conductance c (continued fraction with a random choice of the rounding)"""
    x=1/c
    if x.denominator==1: return col(int(x))
    n=x.numerator//x.denominator+rnd.randint(0,1)            # x = n + y, y = 1/(conductance of the rest)
    y=x-n;z=1/y;                                             # rest has resistance y, conductance z
    m=z.numerator//z.denominator+rnd.randint(0,1);w=z-m
    if w==0: R=None
    else: R=rational(w,rnd)
    H=None                                                   # conductance m from |m| single crossings side by side
    for _ in range(abs(m)): q=col(1 if m>0 else -1);H=q if H is None else ('p',H,q)
    S=R if H is None else (H if R is None else ('p',H,R))
    return S if n==0 else ('s',S,col(n))
def rnd_tangle(rnd,d):
    if d==0 or rnd.random()<.25: return col(rnd.choice((1,-1))*rnd.randint(1,5))
    return (rnd.choice('sp'),rnd_tangle(rnd,d-1),rnd_tangle(rnd,d-1))
def closure(T): return [('u',0)]+draw(T,0)+[('n',0)]
def braidword(rnd,n,L): return [rnd.choice((1,-1))*rnd.randint(1,n-1) for _ in range(L)]
def gen(f,rnd):
    if f=='pretz':
        r=rnd.choice((3,4,5));ps=[rnd.choice((1,-1))*rnd.randint(1,(40,14,9)[r-3]) for _ in range(r-1)];s=-sum(Q(1,x) for x in ps)
        if s==0 or (1/s).denominator!=1 or abs(1/s)>60: return None
        ps.append(int(1/s));rnd.shuffle(ps);T=col(ps[0])
        for x in ps[1:]: T=('p',T,col(x))
        return closure(T)
    if f=='mont':                                            # Montesinos links with rational tangles
        r=rnd.choice((2,3,3));T=None;s=Q(0)
        for _ in range(r):
            q=rnd.randint(2,9);c=Q(rnd.choice([x for x in range(-q+1,q) if x]),q);s+=c;R=rational(c,rnd);T=R if T is None else ('p',T,R)
        if s==0: return closure(T)
        if s.denominator>40 : return None
        return closure(('p',T,rational(-s,rnd)))
    if f=='alg':                                             # general algebraic (arborescent) links
        T=rnd_tangle(rnd,3);c=cond(T)
        if c is None or c==0 or c.denominator>60 or abs(c.numerator)>60: return None
        return closure(('p',T,rational(-c,rnd)))
    if f=='braid': n=rnd.choice((3,4,4,5,5,6));return braid(n,braidword(rnd,n,rnd.randint(9,20)))
    if f=='plat':
        n=rnd.choice((3,4,5));ev=[('u',2*i) for i in range(n)]
        ev+=[('+' if x>0 else '-',abs(x)-1) for x in braidword(rnd,2*n,rnd.randint(12,30))]
        return ev+[('n',2*i) for i in reversed(range(n))]
    if f=='satel':                                           # algebraic link with a knot tied into 2 parallel strands
        ev=gen('alg',rnd)
        if ev is None: return None
        K,wr=longknot(rnd,rnd.randint(3,6));return infect(ev,rnd.randint(0,len(ev)-2),0,2,K,wr)
def ok(ev,mx=75):
    if ev is None or sum(k in '+-' for k,_ in ev)>mx: return False
    c,_,lk=link_data(ev);return c==2 and lk[0][1]==0
if __name__=='__main__':
    f,N,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);rnd=random.Random(seed);cnt=collections.Counter();seen=set();mus=collections.Counter()
    assert a2(gauss(braid(2,[1,1,1]))[0][0],gauss(braid(2,[1,1,1]))[1])==1 and a2(*(lambda g:(g[0][0],g[1]))(gauss(braid(3,[1,-2,1,-2]))))==-1
    left=N;tries=0;distinct=set()
    while left>0 and tries<200*N:
        batch=[]
        while len(batch)<200 and tries<200*N:
            tries+=1;ev=gen(f,rnd)
            if ok(ev) and tuple(ev) not in seen: seen.add(tuple(ev));batch.append(ev)
        V={}
        items=[('%d'%i,ev) for i,ev in enumerate(batch)]
        br=brackets(items) if items else {}
        keep=[]
        for i,ev in enumerate(batch):
            w=link_data(ev)[1];J=jones(br[str(i)],w);X=W(J,2)
            m=a3(ev)
            if X is None:
                cnt['V(-1) not 0']+=1;cnt['  of these with 4 | a_3']+=(m%4==0);continue
            keep.append((ev,at(X,-1),m))
        sb=brackets([('%d_%d'%(i,j),sub(ev,(j,))) for i,(ev,_,_) in enumerate(keep) for j in (0,1)]) if keep else {}
        for i,(ev,x,m) in enumerate(keep):
            v=1
            for j in (0,1): e=sub(ev,(j,));v*=at(jones(sb['%d_%d'%(i,j)],link_data(e)[1]),-1)
            cnt['tested']+=1;left-=1;cnt['W != v']+=(x!=v);cnt['4 does not divide a_3']+=(m%4!=0)
            cnt['COUNTEREXAMPLES']+=((x-v-4*m)%32!=0);cnt['a_3 = 4 mod 8']+=(m%8==4);cnt['a_3 = 0 mod 8, not 0']+=(m%8==0 and m!=0)
            cnt['formula also mod 64 with +']+=((x-v-4*m)%64==0 and m!=0);cnt['formula also mod 64 with -']+=((x-v+4*m)%64==0 and m!=0)
            mus[abs(m)]+=1
            if m: distinct.add((x,v,abs(m)))
            if (x-v-4*m)%32: print('COUNTEREXAMPLE',x,v,m,ev)
            if m or cnt['tested']%20==0:
                l=milnor(ev,3)[1].get((0,0,1),0);cnt['Magnus computed']+=1;cnt['Magnus = -a_3']+=(l==-m);cnt['Magnus = a_3']+=(l==m)
    print(f,'tries',tries,'different (W,v,|mu|) with mu != 0:',len(distinct),dict(cnt),'|a_3|:',dict(sorted(mus.items())),flush=True)
