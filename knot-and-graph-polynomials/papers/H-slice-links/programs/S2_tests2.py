"""Fusions of boundary links (these are homology boundary links; nothing says that they are boundary or slice links).
Closure of a random pure n-braid -> Whitehead doubles of all components -> (mode B: Bing doubles of some) -> k fusions.
argv: folder seed count n k mode"""
import sys,random
sys.path.insert(0,sys.argv[1]); from S2_links import *
seed,N,n,k=map(int,sys.argv[2:6]); mode=sys.argv[6]; rnd=random.Random(seed)
for q in range(1,N+1):
    w=[]
    for _ in range(rnd.randint(n,n+3)):          # product of random conjugates of squares of generators: a pure braid
        i=rnd.randint(1,n-1); c=[rnd.choice([1,-1])*rnd.randint(1,n-1) for _ in range(rnd.randint(0,2))]
        w+=c+[rnd.choice([i,-i])]*2+[-x for x in reversed(c)]
    ev=double(braid(n,w),{c:'W' for c in range(n)},rnd)
    if mode=='B': ev=double(ev,{c:'B' for c in range(n)},rnd)
    for _ in range(k): ev=fuse(ev,rnd,8)
    L=Link(ev); tag='s%d_%d'%(seed,q)
    m=L.milnor(4,True) if len(L.cr)<330 else 'not computed'
    print('I',tag,'%s%d'%(mode,n)+'.f'*k,'mu',L.mu,'crossings',len(L.cr),'alex',L.alex(rnd),'milnor<=4',m)
    print('J',L.out(tag),flush=True)
