"""Item 4 on satellites: the 0-framed 3-parallel of a knot K with a pattern braid P inserted. K slice => concordant to closure(P)."""
from R11_lib import *
def par(b,m):
    w=[]
    for g in b:
        i=(abs(g)-1)*m;blk=[i+m+a-c for a in range(m) for c in range(m)];w+=blk if g>0 else inv(blk)
    return w
knots={"8_20 (slice)":[1,1,1,-2,-1,-1,-1,-2],"3_1#mirror (slice)":[1,1,1,-2,-2,-2],"3_1 (not slice)":[1,1,1],"4_1 (not slice)":[1,-2,1,-2]}
pats={"F":[1,2]*6,"F^-1":inv([1,2]*6),"F a F^-1":[1,2]*6+[1,1,2,2]*2,"F^2":[1,2]*12,"1^4 F":[1]*4+[1,2]*6}
for pn,p in pats.items():
    k=Link(3,p);nu=k.nu;V=jones([(3,p)])[0];j=(nu+1)//2;s0=sig_seifert(3,p)[0]
    print("pattern",pn,"nu",nu,"sigma",s0,"tors",k.tors,"limit",limit(V,j))
    for kn,b in knots.items():
        n=max(map(abs,b))+1;wr=sum(1 if g>0 else -1 for g in b);tw=[1,2]*3
        w=par(b,3)+(inv(tw)*wr if wr>0 else tw*(-wr))+p;m=3*n
        l=Link(m,w);s=sig_seifert(m,w)[0];V=jones([(m,w)])[0]
        print("   ",kn,"nu",l.nu,"sigma",s,"tors",l.tors,"limit",limit(V,j) if order(V)>=j else ("order",order(V)))
