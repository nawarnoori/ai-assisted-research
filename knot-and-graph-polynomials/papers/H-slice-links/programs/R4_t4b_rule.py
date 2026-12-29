# Rule for every linking number: k=lk/4, lam=a3-lk*(a2(K1)+a2(K2)) (Kirk-Livingston): W(-1)-v = 4*lam+8k^2-4k mod 32
import glob
from collections import Counter
C=Counter()
for f in glob.glob('R4_t1_seed*_nonzero_lk.txt'):
    for ln in open(f):
        l,a3,p,q,d=map(int,ln.split('|')[0].split()); assert l%4==0; k=l//4; lam=a3-l*(p+q); assert (lam-k)%4==0
        assert (d-4*lam-8*k*k+4*k)%32==0,(l,a3,p,q,d); C[l,d%32]+=1
print('all agree',sum(C.values()),sorted(C.items()))
