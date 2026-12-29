"""Refutation: own diagrams.  (1) the fusion f294 of the author, rebuilt from its letters; (2) own fusions of BD(Borromean);
(3) Bing doubles of both components of 2-component links with linking number 0; (4) fusions of these."""
import sys,random
sys.path.insert(0,sys.argv[1]); from S2_links import *
rnd=random.Random(7)
def rep(tag,ev,q=6):
    L=Link(ev); lk=L.lk()
    print('I',tag,'mu',L.mu,'crossings',len(L.cr),'lk0',all(lk[i][j]==0 for i in range(L.mu) for j in range(i)),
      'alex',[L.alex(rnd) for _ in range(3)],'milnor',L.milnor(q,L.mu<=4)); print('J',L.out(tag),flush=True)
w=[2,1,3,2,-4,-5,-3,-4]*3+[101,201,103,203,105,205]+[-4,-2]
for a,b in (('+','-'),('-','+')):
    ev=[('u',i) for i in range(6)]
    for l in w: ev+=clasp(l%100-1,a if l<200 else b) if l>100 else [('+' if l>0 else '-',abs(l)-1)]
    rep('f294_author_letters_'+a+b,ev+[('n',i) for i in reversed(range(6))],6)
bor=double(braid(3,[1,-2]*3),{0:'B',1:'B',2:'B'},rnd); rep('BDbor',bor)
wh=double(braid(3,[1,1,-2,1,-2]),{0:'B',1:'B'},rnd); rep('BDwhitehead',wh,8)
k=0
for tr in range(4000):
    ev=fuse(fuse(bor,rnd,2),rnd,2); L=Link(ev)
    if L.mu==4 and L.alex(rnd)==3 and L.milnor(4,True): rep('fuseBor%d'%tr,ev,4); k+=1
    if k==15: break
for src,nm in ((bor,'Bor'),(wh,'Wh')):
  k=0
  for tr in range(1500):
    ev=src
    while Link(ev).mu>3: ev=fuse(ev,rnd,2)
    if Link(ev).alex(rnd)==2: rep('fuse3%s%d'%(nm,tr),ev,4); k+=1
    if k==60: break
