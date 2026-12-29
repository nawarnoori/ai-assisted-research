"""Milnor invariants (all index sequences) of the 3-component links of S2_refute with Alexander nullity 2 and order 1."""
import sys,random
sys.path.insert(0,sys.argv[1]); from S2_links import *
D=sys.argv[1]; info={l.split()[0]:l for l in open(D+'/S2_refute.txt')}
c=[]
for l in open(D+'/S2_refute.links'):
    f=l.split(); t=f[0]
    if t.startswith('fuse3') and 'order 1 ' in info[t]:
        ev=[(f[i],int(f[i+1])) for i in range(1,len(f),2)]; c.append((len(Link(ev).cr),t,ev))
c.sort(key=lambda x:x[:2])
for nm in ('Bor','Wh'):
    for k,t,ev in [x for x in c if nm in x[1]][:int(sys.argv[2])]:
        L=Link(ev); r=None
        for q in (5,6,7,8):
            r=L.milnor(q,True)
            if r: break
        print(t,'mu',L.mu,'crossings',k,'alex',[L.alex() for _ in range(5)],'first non-zero Milnor numbers up to length',q,':',r,'| order 1 |',L.out('')[1:],flush=True)
