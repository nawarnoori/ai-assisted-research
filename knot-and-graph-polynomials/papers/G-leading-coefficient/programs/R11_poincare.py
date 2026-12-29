"""Item 3, the factor 2: Garoufalidis' formula i^(sigma+nu) lambda = J'(-1)/6 + J(-1) sigma/4 with J(s)=V(-1/s), for T(3,5), whose
double branched cover is the Poincare sphere (Casson invariant -1 for the orientation as link of a singularity), and for T(3,6)."""
from R11_lib import *
def dV(V): # dV/dt at s=i, V=sum c s^e, d/dt s^e = (e/2) s^(e-2)
    e,c=V;re=im=Fr(0)
    for k,x in enumerate(c):
        a=ipow(e+k-2,Fr((e+k)*x,2));re+=a[0];im+=a[1]
    return re,im
for name,w in (("T(3,5)",[1,2]*5),("T(3,6)",[1,2]*6),("T(3,-5)",[-1,-2]*5)):
    V=jones([(3,w)])[0];s=sig_seifert(3,w)[0];l=Link(3,w);v=limit(V,0);d=dV(V)
    r=[-d[k]/6+Fr(v[k]*s,4) for k in (0,1)];q=ipow(-(s+l.nu),1)
    lam=(r[0]*q[0]-r[1]*q[1],r[0]*q[1]+r[1]*q[0])
    print(name,"sigma",s,"nu",l.nu,"tors",l.tors,"V(-1)",v,"dV/dt",tuple(map(str,d)),"lambda_Ga =",str(lam[0]),"+ i*",str(lam[1]))
