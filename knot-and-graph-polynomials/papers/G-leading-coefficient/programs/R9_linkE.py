"""R9, item 6: the link E = closure of [z12, s2^-1 z34 s2] s3^-1 on 5 strands, z12=(s1 s2)^6, z34=(s3 s4)^6,
its mirror image, and connected sums (disjoint blocks joined by one letter)."""
from R3_AB import *
z12=[1,2]*6;b_=[-2]+[3,4]*6+[2];w=z12+b_+inv(z12)+inv(b_)+[-3]
def line(name,n,w,J):
    B=Braid(n,w);nu=B.nu
    q=all(B.Q(B.kap[i],B.kap[j],B.y[k],B.y[l])==0 for i,j in combinations(range(nu),2) for k,l in combinations(range(nu),2))
    print(name,"strands",n,"letters",len(w),"nu",nu,"|Tors|",B.tors,"Q=0 on K",q,"c_0..",coeffs(n,w,J))
line("E",5,w,3);line("mirror image of E",5,[-g for g in w],3)
st={};check(5,w,st);print("signed Theorem B for E: [links, c!=0, T-term!=0, odd n, signed failures, failures]",st)
line("E # U_2",6,w,4)       # a split strand adds a trivial component
print("V_E, powers of s:",jones(5,w))
