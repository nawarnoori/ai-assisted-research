from T5_lib import *
import random
def show(n,ev):
    c,w,lk=link_data(ev);r=analyse([ev])[0];print(n,'comps',c,'lk',lk,r,flush=True)
b=brackets([('t',braid(2,[1,1,1]))])['t'];print('right trefoil V in s:',jones(b,3))
show('trefoil',braid(2,[1,1,1]));show('fig8',braid(3,[1,-2,1,-2]))
show('fig8+unknot',braid(4,[1,-2,1,-2]))
show('trefoil+fig8 split',braid(5,[1,1,1,3,-4,3,-4]))
show('Whitehead',braid(3,[1,-2,1,-2,-2]))
show('Borromean',braid(3,[1,-2]*3))
show('ribbr1_138',braid(4,[-2,3,2,-1,-2,1,-2,-3,2,2,-3,3,-1,-2,1,-3,3,-2]))
def pretzel(ps):
    r=len(ps);ev=[('u',0)]+[('u',1+2*i) for i in range(r-1)]
    for i,p in enumerate(ps): ev+=[('+' if p>0 else '-',2*i)]*abs(p)
    return ev+[('n',1+2*i) for i in reversed(range(r-1))]+[('n',0)]
show('P(2,-2,3,-3)',pretzel([2,-2,3,-3]));show('P(2,-3,-6)',pretzel([2,-3,-6]));show('P(3,-4,-12)',pretzel([3,-4,-12]))
show('P(4,-4,3,-3)',pretzel([4,-4,3,-3]));show('P(6,-6,3,-3)',pretzel([6,-6,3,-3]))
rnd=random.Random(1)
for f in range(-3,4):
    for e in '+-': show('Wh double unknot framing %d %s'%(f,e),double(braid(1,[]),[0],rnd,f,1,[e]))
for f in range(-5,6): show('Bing unknot framing %d'%f,double(braid(1,[]),[0],rnd,f,2,['+','-']))
show('Bing trefoil',double(braid(2,[1,1,1]),[0],rnd,0,2,['+','-']))
show('Bing fig8',double(braid(3,[1,-2,1,-2]),[0],rnd,0,2,['+','-']))
show('Wh both of Hopf',double(braid(2,[1,1]),[0,1],rnd,0,1))
