"""Self-tests of Q1_lib, then every invariant of the pair L, L' and of all their sublinks."""
import random
from Q1_lib import *
def ph(z):
    return z
# known values
assert jones([1,1,1],2) == {2:1,6:1,8:-1}
assert jones([1,-2,1,-2],3) == {-4:1,-2:-1,0:1,2:-1,4:1}
assert jones([],2) == {1:-1,-1:-1}
assert signature_nullity([1,1,1],2) == (-2,0)
rng = random.Random(1); tested = 0
for _ in range(3000):
    n = rng.randint(2,5); w = [rng.choice([-1,1])*rng.randint(1,n-1) for _ in range(rng.randint(n-1,14))]
    if len({abs(g) for g in w}) < n-1: continue
    v = jones(w,n); nu, tors = homology(w,n); sig, nu2 = signature_nullity(w,n)
    assert nu == nu2
    k, quo = order_and_quotient(v)
    det = 1
    for x in tors: det *= x
    re, im = at_i(v)
    if nu == 0:
        # V(-1) = i^(-sign) |det| up to the convention for the square root; test i^(sign) or i^(-sign)
        u = {0:(1,0),1:(0,1),2:(-1,0),3:(0,-1)}[(sig) % 4]
        assert (re,im) == (det*u[0],det*u[1]), (w,re,im,sig,det)
    else: assert (re,im) == (0,0) and k >= 1
    # Markov moves
    c = rng.choice([-1,1])*rng.randint(1,n-1)
    assert jones([c]+w+[-c],n) == v and jones(w+[n],n+1) == v and jones(w+[-n],n+1) == v
    tested += 1
print('self-tests passed on', tested, 'random braids: V(-1) against homology and signature, nullity two ways, Markov moves')

L = [2,1,3,2,2,1,3,2,1,1,-3,-3,-3,-3]
Lp = L + [-2,-4,-4,-4,3,4,4,4,2]
split = L + [-2,-4,-4,-4,4,4,4,2]
for name, w, n in (('L',L,4),("L'",Lp,5),("L' without the letter 3 (split union)",split,5)):
    v = jones(w,n); k, quo = order_and_quotient(v)
    print('\n==', name, w, 'strands', n)
    print('V =', show(v)); print('order at t=-1:', k, ' V/(t+1)^k =', show(quo), ' value at q=i:', at_i(quo))
    if k > 1:
        print('limit of V/(t+1):', (0,0))
    print('components of strands', components(w,n)); print('linking', linking(w,n))
    nu, tors = homology(w,n); print('nullity', nu, 'torsion of H_1', tors)
    try: print('signature, nullity from Seifert matrix', signature_nullity(w,n))
    except ValueError as e: print(e)
print('\n== sublinks: components, then V, homology, for L and L\'')
cL, cP = components(L,4)[1], components(Lp,5)[1]
for r in range(1,5):
    for S in combinations(range(4), r):
        for nm, w, n in (('L ',L,4),("L'",Lp,5)):
            sw, sn = sublink(w,n,set(S)); v = jones(sw,sn)
            print(nm, S, sw, sn, '| order', order_and_quotient(v)[0], '| H1', homology(sw,sn), '| V =', show(v))
