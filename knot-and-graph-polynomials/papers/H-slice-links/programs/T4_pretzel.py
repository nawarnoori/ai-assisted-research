"""Pretzel links with Euler number 0: writes diagrams for T1_w (argv 'links') or compares its output (argv: file) with
Delta(1)-6Delta''(1), where Delta is the hand formula for the Seifert manifold, computed from its cyclotomic-type factors by long division."""
import sys
from math import lcm,prod
P=[(2,-3,-6),(2,-2,3,-3),(6,-6,3,-3)]
def ev(p):
    r=len(p); e=['u 0']+['u %d'%(1+2*i) for i in range(r-1)]
    for i,x in enumerate(p): e+=[('+' if x>0 else '-')+' %d'%(2*i)]*abs(x)
    return e+['n %d'%(1+2*i) for i in reversed(range(r-1))]+['n 0']
name=lambda p:'P_'+'_'.join(map(str,p))
if sys.argv[1]=='links':
    for p in P: print(name(p),*ev(p))
else:
    out={l.split()[0]:l.strip() for l in open(sys.argv[1])}
    for p in P:
        a=lcm(*map(abs,p)); n=[1]
        def mul(f,k): return [(f[i-k] if i>=k else 0)-(f[i] if i<len(f) else 0) for i in range(len(f)+k)]
        def div(f,k):
            f=f[:]; q=[0]*(len(f)-k)
            for i in reversed(range(len(q))): q[i]=f[i+k]; f[i+k]=0; f[i]+=q[i]
            assert not any(f); return q
        for k in [a]*(len(p)-2)+[1,1]: n=mul(n,k)
        for x in p: n=div(n,a//abs(x))
        h=len(n)//2; D={j-h:c for j,c in enumerate(n) if c}; d1=sum(D.values()); d2=sum(c*j*(j-1) for j,c in D.items())
        print(p,'Delta',D,'Delta(1)',d1,'= prod|p|/a^2:',prod(map(abs,p))/a**2,'Delta(1)-6Delta\'\'(1) =',d1-6*d2,'| diagram:',out[name(p)])
