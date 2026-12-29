"""The example with 3 components, nullity 1; and examples with nullity 2, 3 by split unions and connected sums."""
from Q1_lib import *
D4 = [-2,-1]*6                               # (sigma_1 sigma_2)^(-6)
M  = [1]*12 + D4
Mp = M + [3,-2,-2,3,2,2,-3]
def rep(name,w,n):
    v = jones(w,n); k,quo = order_and_quotient(v)
    print(name,'| strands',n,'| letters',len(w),'| components',components(w,n)[1],'| nullity, torsion',homology(w,n),'| order',k,'| leading value at q=i',at_i(quo),'\n    linking',linking(w,n),'\n    V =',show(v)); return v
vM,vMp = rep('M',M,3),rep("M'",Mp,4)
assert vM == jones([1,-2,-1,-1,-2,-2,-1,-1,-2]+[1]*7,3) and vMp == jones([1,-2,-1,-1,-2,-2,-1,-1,-2]+[1]*7+[3,-2,-2,3,2,2,-3],4)
print("signatures",signature_nullity(M,3),signature_nullity(Mp,4))
rep("M' with the middle letter 3 removed",M+[3,-2,-2,2,2,-3],4)
for r in (1,2):
    for S in combinations(range(3),r):
        a,b = sublink(M,3,set(S)),sublink(Mp,4,set(S)); print('sublink',S,homology(*a),homology(*b),'orders',order_and_quotient(jones(*a))[0],order_and_quotient(jones(*b))[0],'V equal:',jones(*a)==jones(*b))
K = [2,1,3,2,2,1,3,2,1]+[-3]*8; vK = rep('K(1,-8)',K,4)
print("V of K(1,-8) equals V of M or of its mirror image:",vK == vM, {-e:c for e,c in vK.items()} == vM)
print('family sigma_1^k (sigma_1 sigma_2)^(-6): k, H_1, limit of V/(t+1)')
for k in range(-4,15,2):
    w = [1]*k if k > 0 else [-1]*(-k); v = jones(w+D4,3); o,quo = order_and_quotient(v)
    print('  ',k,homology(w+D4,3),at_i(quo) if o == 1 else ('order',o))
print('--- nullity 2 and 3')
rep('M + circle',M,4); rep("M' + circle",Mp,5)
# Z: two components, nullity 1, connected Seifert surface, sum along strand 1 of M (the same component of M and M')
Z = [1,1,1,-2,1,1,-2,-2]
import itertools
for length in range(4,9):
    for w in itertools.product((1,-1,2,-2),repeat=length):
        w = list(w)
        if {1,2} <= {abs(x) for x in w} and components(w,3)[1] == 2 and homology(w,3)[0] == 1 and jones(w,3) not in ({1:-1,-1:-1},) : Z = w; break
    else: continue
    break
rep('Z',Z,3)
sh = lambda w,k: [x+k if x > 0 else x-k for x in w]
rep('Z # M',Z+sh(M,2),5); rep("Z # M'",Z+sh(Mp,2),6)
rep('Z # Z # M',Z+sh(Z,2)+sh(M,4),7); rep("Z # Z # M'",Z+sh(Z,2)+sh(Mp,4),8)
