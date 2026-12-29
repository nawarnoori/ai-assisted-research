import sys,random
sys.path.insert(0,sys.argv[1]); from S2_links import *
random.seed(5)
T={'unknot':braid(1,[]),'unlink4':braid(4,[]),'trefoil':braid(2,[1]*3),'hopf':braid(2,[1,1]),'whitehead':braid(3,[1,1,-2,1,-2]),
 'borromean':braid(3,[1,-2]*3),'T33':braid(3,[1,2]*3),'T36':braid(3,[1,2]*6),'ribbon_conj':braid(3,[1,2,2,-1]*1+[-1,-2,-2,1])}
T['trefoilplat']=plat(2,[2,2,2])
T['BDunknot']=double(T['unknot'],{0:'B'}); T['Whunknot']=double(T['unknot'],{0:'W'})
T['BDhopf1']=double(T['hopf'],{0:'B'}); T['BDhopf12']=double(T['hopf'],{0:'B',1:'B'})
T['Whhopf1']=double(T['hopf'],{0:'W'}); T['Whhopf12']=double(T['hopf'],{0:'W',1:'W'})
T['BDtrefoil']=double(T['trefoil'],{0:'B'}); T['Whtrefoil']=double(T['trefoil'],{0:'W'})
T['BDwhitehead12']=double(T['whitehead'],{0:'B',1:'B'})
T['BDbor1']=double(T['borromean'],{0:'B'})
T['BDbor']=double(T['borromean'],{0:'B',1:'B',2:'B'})
T['Whbor']=double(T['borromean'],{0:'W',1:'W',2:'W'})
for k,ev in T.items():
    L=Link(ev); lk=L.lk(); q=6
    print('I',k,'mu',L.mu,'crossings',len(L.cr),'lk',[lk[i][j] for i in range(L.mu) for j in range(i)],'alex',L.alex(),
      'milnor(non-repeated, length<=%d)'%max(q,L.mu),L.milnor(max(q,L.mu)),
      'milnor(all, length<=5)',L.milnor(5,True) if L.mu<=4 else '-')
    print('J',L.out(k))
