# Compares the residues c_0..c_4 (trace formula, this folder) with M18_eval (independent planar-matching program), up to units.
import sys,subprocess; sys.argv=['x','7','11','0',sys.argv[1]]
exec(open(__file__.replace('H1_compare','H1_general')).read().split("done=0")[0])
words=[(5,[]),(5,C)]
for nn in (5,7):
    n=nn
    while sum(a==nn for a,_ in words)<14+2*(nn==5): 
        w=randbraid(n-5)
        if an(w,3)[1]==4: words.append((nn,w))

import os
ev=sys.argv[4]; inp=''.join('braid %d %s\n'%(nn,' '.join(map(str,reversed(w)))) for nn,w in words if w)
out=subprocess.run([ev],input=inp,capture_output=True,text=True).stdout.split('\n')
def shifts(v):   # +-t^i v modulo 729 and x^6
    for sg in (1,-1):
        u=[sg*a%729 for a in v]
        for i in range(1458):
            yield u
            u=[((u[j-1] if j else 0)-u[j])%729 for j in range(6)]
good=0;tot=0
for (nn,w),l in zip([x for x in words if x[1]],out):
    f=list(map(int,l.split())); V=[a%729 for a in calV(w,nn)]
    q=[a%729 for a in f[:6]]; r=(V[4]-V[2]//3)*(V[2]//3)%3; tot+=1
    # M18 closes n strands as a plat on 2n points; both values are V up to a unit (possibly with t -> 1/t)
    ok=any(u==q for u in shifts(V)); good+=ok and f[6]==4 and (f[7]-r)%3==0
    if tot==1: print('Chen link (closure of c): this folder',V,' M18',q,'d,rho',f[6:],'rho here',r)
print('agreement up to units:',good,'of',tot); print('trivial link, 5 components:',calV([],5))
