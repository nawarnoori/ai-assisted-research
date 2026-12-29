"""Referee's test links for Theorem 1: Bing/Whitehead doubles, iterated, and fusions of them. argv: folder seed count maxwidth minimal_mu"""
import sys,random
sys.path.insert(0,sys.argv[1]); from S2_links import *
rnd=random.Random(int(sys.argv[2])); N=int(sys.argv[3]); MW=int(sys.argv[4])
def width(ev):
    m=c=0
    for t,_ in ev: c+={'u':2,'n':-2}.get(t,0); m=max(m,c)
    return m
def allk(ev,f): return {c:f(c) for c in range(Link(ev).mu)}
def base():
    n=rnd.choice([2,2,3,3,4,5]); 
    if rnd.random()<.5: return 'braid%d'%n,braid(n,[rnd.choice([1,-1])*rnd.randint(1,n-1) for _ in range(rnd.randint(2,9))])
    return 'plat%d'%n,plat(n,[rnd.choice([1,-1])*rnd.randint(1,2*n-2) for _ in range(rnd.randint(2,10))])
seen=0; tries=0
while seen<N:
    tries+=1; name,ev=base(); mu=Link(ev).mu
    r=rnd.random()
    if mu==1:                       # Bing doubles of knots, iterated
        ev=double(ev,{0:'B'},rnd); name+='.B'
        k=rnd.choice([{0:'B',1:'B'},{0:'B'},{0:'B',1:'W'}])
        ev=double(ev,k,rnd); name+='.'+''.join(k.values())
    else:                           # Whitehead doubles (boundary link), then perhaps Bing doubles of some components
        ev=double(ev,allk(ev,lambda c:'W'),rnd); name+='.W'
        if width(ev)<=MW//2 and rnd.random()<.9:
            k={c:'B' for c in range(mu) if rnd.random()<.8}; ev=double(ev,k,rnd); name+='.'+'B'*len(k)
    if width(ev)>MW: continue
    mu=Link(ev).mu
    while mu>int(sys.argv[5]) and rnd.random()<.55:
        e=fuse(ev,rnd,5)
        if e is None: break
        ev=e; mu=Link(ev).mu; name+='.f'
    if mu<int(sys.argv[5]) or width(ev)>MW or len(ev)>900: continue
    L=Link(ev); seen+=1
    m=L.milnor(4,True) if len(L.cr)<260 else 'not computed'
    print('I','t%s_%d'%(sys.argv[2],seen),name,'mu',mu,'crossings',len(L.cr),'width',width(ev),'alex',L.alex(rnd),'milnor<=4',m)
    print('J',L.out('t%s_%d'%(sys.argv[2],seen)),flush=True)
