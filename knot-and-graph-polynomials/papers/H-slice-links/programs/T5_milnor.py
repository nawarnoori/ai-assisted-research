"""Milnor numbers of a link from its diagram (Magnus expansions of the longitudes, computed by Milnor's iteration), length <= D+1."""
from T5_lib import *
def mulp(a,b,D):
    r={}
    for u,x in a.items():
        for v,y in b.items():
            if len(u)+len(v)<=D: w=u+v;r[w]=r.get(w,0)+x*y
    return {k:v for k,v in r.items() if v}
def inv(a,D):
    n={k:-v for k,v in a.items() if k!=()};r={():1};p={():1}
    for _ in range(D): 
        p=mulp(p,n,D)
        for k,v in p.items(): r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v}
def milnor(ev,D):
    """list of longitudes (framing 0) as truncated series; coefficient of the word I in longitude j is mu(I j)"""
    c,comp,d,cross=trace(ev);bynode={}
    cur=[];nid=0;top={};bot={};
    for t,(k,a) in enumerate(ev):
        if k=='u': bot[nid]=nid+1;bot[nid+1]=nid;cur[a:a]=[nid,nid+1];nid+=2
        elif k=='n': x,y=cur[a],cur[a+1];top[x]=y;top[y]=x;del cur[a:a+2]
        else:
            x,y=cur[a],cur[a+1];o,u=(x,y) if k=='+' else (y,x);s=(1 if k=='+' else -1)*d[x]*d[y]
            bynode.setdefault(o,[]).append((t,'o',s));bynode.setdefault(u,[]).append((t,'u',s));cur[a],cur[a+1]=y,x
    under=[[] for _ in range(c)];arc={}
    for i in range(c):
        x0=x=min(n for n in comp if comp[n]==i);up=1
        while True:
            l=sorted(bynode.get(x,[]));l=l if up==1 else l[::-1]
            for t,kind,s in l:
                if kind=='u': under[i].append((t,s))
                else: arc[t]=(i,len(under[i]))
            x=top[x] if up==1 else bot[x];up=-up
            if x==x0: break
    gen=[{():1,(i,):1} for i in range(c)];mer={(i,j):gen[i] for i in range(c) for j in range(len(under[i])+1)}
    for it in range(D+1):
        new={};lon=[]
        im={k:inv(v,D) for k,v in mer.items()}
        for i in range(c):
            l={():1};new[(i,0)]=gen[i]
            for j,(t,s) in enumerate(under[i]):
                u=arc[t];l=mulp(l,mer[u] if s>0 else im[u],D)
                new[(i,j+1)]=mulp(mulp(inv(l,D),gen[i],D),l,D)
            w=sum(s for t,s in under[i] if arc[t][0]==i);g=gen[i] if w<0 else inv(gen[i],D)
            for _ in range(abs(w)): l=mulp(l,g,D)
            lon.append(l)
        mer=new
    return lon
def first(ev,D):
    """first non-vanishing Milnor numbers: (length, dict) or None if all of length <= D+1 vanish"""
    lon=milnor(ev,D);best=None
    for j,l in enumerate(lon):
        for w,x in l.items():
            if w and (best is None or len(w)+1<best): best=len(w)+1
    if best is None: return None
    return best,{''.join(str(q+1) for q in w)+str(j+1):x for j,l in enumerate(lon) for w,x in l.items() if len(w)+1==best}
if __name__=='__main__':
    import sys,random,collections
    print('Hopf',first(braid(2,[1,1]),2));print('Whitehead',first(braid(3,[1,-2,1,-2,-2]),3));print('Borromean',first(braid(3,[1,-2]*3),2))
    print('ribbr1_138',first(braid(4,[-2,3,2,-1,-2,1,-2,-3,2,2,-3,3,-1,-2,1,-3,3,-2]),5))
    # control links with linking number 0 and Laurent W: compare the failure modulo 32 with mu(1122)
    sys.argv=['x','control2','0','0'];exec(open(HERE+'/T5_test.py').read().split('def gen')[0])
    rnd=random.Random(77);cnt=collections.Counter()
    for _ in range(60):
        evs=[pure(rnd.choice((3,4,5)),rnd.randint(8,18),2,True) for _ in range(500)]
        for ev,r in zip(evs,analyse(evs)):
            if r[(0,1)] is None: cnt['not Laurent']+=1;continue
            cnt['Laurent']+=1;d=r[(0,1)]-r[(0,)]*r[(1,)]
            if d==0: continue
            f=first(ev,3);m=None if f is None else f[1].get('1122',f[1].get('2211','?'))
            cnt[('d mod 32',d%32,'mu(1122)',m)]+=1
    print(dict(cnt))
    import T5_montesinos as TM
    c2=collections.Counter()
    evs=[(ps,ev) for ps,ev in TM.good if link_data(ev)[2][0][1]==0 and sum(map(abs,ps))<45]
    for (ps,ev),r in zip(evs,analyse([e for _,e in evs])):
        d=r[(0,1)]-r[(0,)]*r[(1,)];f=first(ev,3);m=0 if f is None else f[1].get('1122',f[1].get('2211','?'))
        c2[('pretzel d mod 32',d%32,'mu(1122) mod 8',m if m=='?' else m%8)]+=1
    print(dict(c2))
