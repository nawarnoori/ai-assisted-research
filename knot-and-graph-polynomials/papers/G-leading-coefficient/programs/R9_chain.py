"""which closed braid is the pretzel link P(a1..ar), a_i and r even: compare |det| over orders of the columns and both sides of the last band"""
from R3_core import *
from itertools import permutations
for r in (4,6):
    T=[[2,-4,6,8,10,-12][:r],[4,6,-2,-8,2,2][:r],[-6,4,4,2,-4,8][:r]]
    ok=[]
    for sg in (1,-1):
        for perm in permutations(range(r)):
            if perm[0]!=0:continue
            good=True
            for a in T:
                w=[]
                for i in perm:
                    s=1 if a[i]>0 else -1
                    if i<r-1:w+=[(i+1)*s]*abs(a[i])
                    else:
                        h=[sg*x for x in range(r-1,1,-1)];w+=h+[s]*abs(a[i])+inv(h)
                n,w=(r+1,w+[r]);B=Braid(n,w)
                p=Fr(1)
                for x in a:p*=x
                d=abs(p*sum(Fr(1,x) for x in a))
                if (B.tors if B.nu==0 else 0)!=d:good=False;break
            if good:ok.append((sg,perm))
    print(r,len(ok),ok[:6])
