"""Orientation used by K2_cover.py. usage: python3 G_orientation.py
1. The closure of sigma_1^2, as the program draws it in the axes (x,y,z), has a linking number. It is -1, so sigma_1 is drawn as a negative crossing.
2. For T(3,6), T(4,4) and T(3,12) the integral of eta_ab^a^b in the orientation of the axes. By hand it is +1, +1/2 and +2 when sigma_1 is a positive crossing."""
import sys; sys.dont_write_bytecode=True
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from K2_cover import link_path, ell
from K2_alg import L
from fractions import Fraction as F
import itertools
def braid_strands(w,n):  # follow each component in the direction of increasing y inside the braid
    E,_=link_path(w,n); ad={}
    for e in E:
        a,b=tuple(e); ad.setdefault(a,[]).append(b); ad.setdefault(b,[]).append(a)
    seen=set();comps=[]
    for k in range(n):
        s=(k,0,1)
        if s in seen: continue
        p,q=s,(k,1,1);c=[s]
        while q!=s:
            c.append(q); p,q=q,next(z for z in ad[q] if z!=p)
        seen|=set(c);comps.append(c)
    return comps
def lk(A,B):  # signed crossings of A over B from a generic direction, by shifting B slightly
    ex,ey=F(1,3),F(1,7); t=0
    # shear so that vertical edges project to nothing degenerate
    def pr(p,sh): x,y,z=p; return (x+F(z,50)+ (ex if sh else 0)*F(1,20), y+F(z,31)+(ey if sh else 0)*F(1,20), F(z))
    for i in range(len(A)):
        a0,a1=pr(A[i],0),pr(A[(i+1)%len(A)],0)
        for j in range(len(B)):
            b0,b1=pr(B[j],1),pr(B[(j+1)%len(B)],1)
            u=(a1[0]-a0[0],a1[1]-a0[1]);v=(b1[0]-b0[0],b1[1]-b0[1]);d=u[0]*v[1]-u[1]*v[0]
            if d==0: continue
            r=(b0[0]-a0[0],b0[1]-a0[1]); s=(r[0]*v[1]-r[1]*v[0])/d; q=(r[0]*u[1]-r[1]*u[0])/d
            if 0<s<1 and 0<q<1:
                za=a0[2]+s*(a1[2]-a0[2]);zb=b0[2]+q*(b1[2]-b0[2]);assert za!=zb
                t+=(1 if d>0 else -1)*(1 if za>zb else -1)   # over x under > 0 is a positive crossing
    assert t%2==0
    return t//2
HOPF=[(0,0,0),(4,0,0),(4,4,0),(0,4,0)],[(2,2,-3),(2,2,3),(9,2,3),(9,2,-3)]   # a circle, counterclockwise from above, and a curve that goes up through it
def orientation():
    """(linking number of the positive Hopf link, linking number of the closure of sigma_1^2 as drawn, list of (name, l(ab;ab) of the program, Q(a,b;a,b)))"""
    out=[]
    for name,w,n in (('T(3,6)',[1,2]*6,3),('T(4,4)',[1,2,3]*4+[4],5),('T(3,12)',[1,2]*12,3)):
        nu,tor,al,l,_=ell(w,n); assert nu==2
        k=[]                                   # colourings that belong to the basis of classes, and region coordinates, as in K2_test_C.py
        for r in al:
            y=[0]
            for d in r: y.append(y[-1]+d)
            m=sum((-1)**i*z for i,z in enumerate(y)); k.append([z-m for z in y])
        kap=[]
        for v in k:
            r=[0]
            for z in v: r.append(z-r[-1])
            kap.append([r[m]-r[m+1] for m in range(n)])
        out.append((name,l[(0,1),(0,1)],L(w,n,False).Q(kap,k)[3,3]))
    return lk(*HOPF),lk(*braid_strands([1,1],2)),out
if __name__=='__main__':
    a,b,c=orientation()
    print('calibration, positive Hopf link:',a); print('closure of sigma_1^2 as drawn by the program:',b)
    for name,l,q in c: print(name,'l(ab;ab) in the orientation of the program',l,' Q(a,b;a,b)',q)
