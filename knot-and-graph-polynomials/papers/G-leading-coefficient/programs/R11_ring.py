"""Item 7(b): the braid words X1_ring_j.word of Paper F (only the words are used). c_j = |Tors| 2^j-type top coefficient by my own code."""
from R11_lib import *
import sys
for j in map(int,sys.argv[1].split(",")):
    d=list(map(int,open(HERE+"/../../F-jones-and-colourings/programs/X1_ring_%d.word"%j).read().split()))
    n,w=d[0],d[2:];l=Link(n,w);l.data();q=l.Qelt();c=abs(l.tors*top(divpow(q,j),l.nu));v=lambda c,p:0 if c%p else 1+v(c//p,p)
    df=1
    for k in range(3,2*j+2,2): df*=k
    print("j",j,"strands",n,"letters",len(w),"nu",l.nu,"tors",l.tors,"|c_j|",c,"v2,v3",v(c,2),v(c,3),"gcd with 12^j and 4^j(2j+1)!!:",math.gcd(c,12**j,4**j*df),"expected",3*4**j,flush=True)
    if j==3:
        try: print("   from Kauffman states:",limit(jones([(n,w)])[0],3))
        except RuntimeError as e: print("   Kauffman: overflow of 128 bits")
