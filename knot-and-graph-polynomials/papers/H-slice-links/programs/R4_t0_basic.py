from R4_lib import *
B=lambda w,n:Dia(braid_closure(w,n))
for nm,w,n in [('unknot',[],1),('O2',[],2),('trefoil',[1,1,1],2),('Hopf',[1,1],2),('fig8',[1,-2,1,-2],3),('Whitehead',[1,-2,1,-2,-2],3),('Borr',[1,-2]*3,3),('paper a',[2,1,1,2,2,1,1,2,1],3),('paper b',[1,-3,-2,3,1,-2,-3,1,2,2],4)]:
    D=B(w,n); V=D.V(); W=divW(V,D.mu); print(nm,D.mu,D.lk,'V',dict(sorted(V.items())),'W',W and dict(sorted(W.items())),W and ev1(W),'conway',conway_braid(w,n))
U=B([],1)
for e in [(1,1),(1,-1),(-1,1),(-1,-1)]:
    d=Dia(bing(U,{0},e)); W=divW(d.V(),d.mu); print('Bing(U)',e,d.mu,d.lk,W)
H=B([1,1],2); d=Dia(bing(H,{0},(1,-1))); print('Bing(Hopf)',d.mu,d.lk,sorted(d.V().items()))
d=Dia(bing(H,{0},(1,1))); print('Bing(Hopf)',d.mu,d.lk,sorted(d.V().items()))
print('Borr',sorted(B([1,-2]*3,3).V().items()))
d=Dia(whitehead(H,{0})); print('Wh(Hopf)',d.mu,d.lk,sorted(d.V().items()))
