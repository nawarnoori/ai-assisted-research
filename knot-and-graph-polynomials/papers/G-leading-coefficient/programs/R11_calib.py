from R11_lib import *
import R11_lib,sys
rng=random.Random(5)
# signature conventions
print("trefoil, Hopf (Seifert):",sig_seifert(2,[1,1,1]),sig_seifert(2,[1,1]))
for n,w,r in [(2,[1,1,1],()),(2,[1,1],()),(2,[1,1],(0,)),(3,[1,-2,1,-2],())]: print("GL raw (sign,mu)",w,r,sig_GL(n,w,r))
bad=0;cnt=0;badn=0;res={}
W=[]
for t in range(1500):
    n=rng.randint(2,6);w=rand_word(rng,n,rng.randint(2,22));W.append((n,w))
for (n,w),V in zip(W,jones(W)):
    s,z=sig_seifert(n,w);g,mu=sig_GL(n,w);l=Link(n,w)
    if z!=l.nu:badn+=1
    for cs in (1,-1):
        for cm in (1,-1): res[cs,cm]=res.get((cs,cm),0)+(s==cs*g+cm*mu)
    if l.nu==0:
        cnt+=1;bad+= limit(V,0)!=ipow(s,l.tors)
print("nullity mismatch",badn,"; V(-1)=i^sig|Tors| failures",bad,"of",cnt,"; GL sign convention agreement",res)
V=jones([(3,[1,2]*6)])[0];l=Link(3,[1,2]*6);R=l.R()
print("T(3,6): sigma",sig_seifert(3,[1,2]*6),"order",order(V),"limit",limit(V,1),"R(ab;ab)",R[0,1,0,1])
