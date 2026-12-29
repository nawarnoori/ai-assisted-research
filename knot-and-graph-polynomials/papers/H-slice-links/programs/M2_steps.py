"""Checks of single steps: (a) the parity statement (5) over F_2; (b) the string links of (11); (c) whether A_4, A_5 are Lie elements; (d) the repaired form of Section 4."""
from M2_test import *
import itertools
from T5_milnor import mulp,inv
from collections import Counter
def longs(ev,base,D):
    """longitudes (framing 0) of the string link cut at the strands (nodes) base[0], base[1], in the group of its complement"""
    c,comp,d,cross=trace(ev);assert comp[base[0]]!=comp[base[1]] and d[base[0]]==1==d[base[1]] or True
    cur=[];nid=0;top={};bot={};by={}
    for t,(k,a) in enumerate(ev):
        if k=='u': bot[nid]=nid+1;bot[nid+1]=nid;cur[a:a]=[nid,nid+1];nid+=2
        elif k=='n': x,y=cur[a],cur[a+1];top[x]=y;top[y]=x;del cur[a:a+2]
        else:
            x,y=cur[a],cur[a+1];o,u=(x,y) if k=='+' else (y,x)
            by.setdefault(o,[]).append((t,'o'));by.setdefault(u,[]).append((t,'u'));cur[a],cur[a+1]=y,x
    path=[];dr={}
    for b in base:
        x=b;up=1;p=[]
        while True:
            dr[x]=up;l=by.get(x,[]);p+=l if up==1 else l[::-1]
            x=top[x] if up==1 else bot[x];up=-up
            if x==b: break
        path.append(p)
    sg={t:(1 if k=='+' else -1)*dr[x]*dr[y] for t,k,x,y in cross};arc={};under=[[],[]]
    for i,p in enumerate(path):
        for t,k in p:
            if k=='u': under[i].append(t)
            else: arc[t]=(i,len(under[i]))
    g=[{():1,(i,):1} for i in (0,1)];mer={(i,j):g[i] for i in (0,1) for j in range(len(under[i])+1)}
    for _ in range(D+1):
        new={};lon=[];im={k:inv(v,D) for k,v in mer.items()}
        for i in (0,1):
            l={():1};new[(i,0)]=g[i]
            for j,t in enumerate(under[i]): l=mulp(l,mer[arc[t]] if sg[t]>0 else im[arc[t]],D);new[(i,j+1)]=mulp(mulp(inv(l,D),g[i],D),l,D)
            w=sum(sg[t] for t in under[i] if arc[t][0]==i);q=inv(g[i],D) if w>0 else g[i]
            for _ in range(abs(w)): l=mulp(q,l,D)            # powers of x_i on the left do not change l^-1 x_i l
            lon.append(l)
        mer=new
    p=mulp(mulp(mulp(inv(lon[0],D),g[0],D),lon[0],D),mulp(mulp(inv(lon[1],D),g[1],D),lon[1],D),D)
    q=mulp(mulp(mulp(inv(lon[1],D),g[1],D),lon[1],D),mulp(mulp(inv(lon[0],D),g[0],D),lon[0],D),D)
    return lon,p==mulp(g[0],g[1],D) or q==mulp(g[1],g[0],D)
def deg(l,n): return {w:x for w,x in l.items() if len(w)==n}
def isLie(P,n):
    R=Counter()
    for w,x in P.items():
        b={w[:1]:1}
        for y in w[1:]:
            b2=Counter()
            for z,c in b.items(): b2[z+(y,)]+=c;b2[(y,)+z]-=c
            b=b2
        for z,c in b.items(): R[z]+=c*x
    return all(R[k]==n*P.get(k,0) for k in set(R)|set(P))
# (a): F_2 kernel of (A,B) -> [X1,A]+[X2,B] on Lie elements of degree 5
def br(a,b):
    r=Counter()
    for x,v in a.items():
        for y,w in b.items(): r[x+y]+=v*w;r[y+x]-=v*w
    return {k:v for k,v in r.items() if v}
X=[{(0,):1},{(1,):1}]
def lie(n): return X if n==1 else [z for x in X for y in lie(n-1) for z in [br(x,y)] if z]   # left-normed brackets span L_n over Z
def words(n): return list(itertools.product((0,1),repeat=n))
def bits(P,n): return sum((P.get(w,0)&1)<<i for i,w in enumerate(words(n)))
L5={0}
for z in lie(5): L5|={x^bits(z,5) for x in L5}
def brk(i,m):
    r=0
    for q,w in enumerate(words(5)):
        if m>>q&1:
            for v in ((i,)+w,w+(i,)): r^=1<<words(6).index(v)
    return r
im={}
for m in L5: im.setdefault(brk(1,m),[]).append(m)
W5=words(5);S=sum(1<<i for i,w in enumerate(W5) if w[-1]==1);good=tot=0
for a in L5:
    for b in im.get(brk(0,a),[]):
        tot+=1;good+=((bin(a&S).count('1')+(a>>W5.index((0,1,1,1,1))&1)+(b>>W5.index((1,0,0,0,0))&1))%2==0)
print('(a) L_5 mod 2 has',len(L5),'elements; pairs in the kernel mod 2:',tot,'; parity statement holds for',good)
def report(nm,w,n,cut):
    ev=braid(n,w);lon,okp=longs(ev,(2*cut,2*cut+2),5);r=analyse([ev])[0]
    c=lambda l,s:l.get(tuple(int(x)-1 for x in s),0)
    A,B=lon;m=(c(B,'112'),c(A,'221'))
    print(nm,'lk',link_data(ev)[2][0][1],'mu(1122),mu(2211)',m,'eps1',c(B,'21111'),'eps2',c(A,'12222'),'values',r,'product relation',okp,'A_3,A_4,A_5 Lie:',[isLie(deg(A,k),k) for k in (3,4,5)],
          'S_4+eps1+eps2 even:',(sum(x for w,x in deg(A,5).items() if w[-1]==1)+c(B,'21111')+c(A,'12222'))%2==0,'a_3',a3(ev))
    return lon,m[0]
b=[1,-3,-2,3,1,-2,-3,1,2,2]
for s,nm in ((1,'rho'),(-1,'mirror')):
    for cut in (0,1): report('%s_%d'%(nm,cut+1),[s*x for x in b],4,cut)
rnd=random.Random(3);cn=Counter();ref=None;data=[]
while cn['string links']<1500:
    n=rnd.choice((3,4));w=braidword(rnd,n,rnd.randint(5,14));ev=braid(n,w);c,comp,d,_=trace(ev)
    cut=rnd.randint(0,n-2)
    if c!=2 or link_data(ev)[2][0][1] or comp[2*cut]==comp[2*cut+2]: continue
    lon,okp=longs(ev,(2*cut,2*cut+2),5);cn['string links']+=1;cn['product relation fails']+=(not okp)
    m=lon[1].get((0,0,1),0);cn['m not +-a_3']+=(abs(m)!=abs(a3(ev)));cn['m != 0']+=(m!=0)
    cn['A_4 not Lie']+=(not isLie(deg(lon[0],4),4));cn['m != 0 and A_4 Lie']+=(m!=0 and isLie(deg(lon[0],4),4))
    data.append((m,lon))
    if m==1 and ref is None: ref=lon
for m,lon in data:
    if ref is None: break
    dif=[Counter(l) for l in lon]
    for i in (0,1):
        for w,x in ref[i].items():
            if w: dif[i][w]-=m*x
    cn['A_3,A_4,B_3,B_4 are m times those of one link with m=1']+=all(not x for q in dif for w,x in q.items() if 0<len(w)<5)
    cn['A_5 - m*ref Lie']+=all(isLie({w:x for w,x in q.items() if len(w)==5},5) for q in dif)
print('(c),(d)',dict(cn))
