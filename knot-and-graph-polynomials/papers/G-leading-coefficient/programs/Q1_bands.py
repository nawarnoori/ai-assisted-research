"""For a link L (closed braid on n strands, nullity 1, order 2) add a split trivial strand n+1 and one band
g s g^-1 at every place of the word; list the shortest words with order 1.  Usage: Q1_bands.py <L|K3> <longest g>"""
import sys
from Q1_lib import *
base = {'L':([2,1,3,2,2,1,3,2,1,1,-3,-3,-3,-3],4), 'K3':([1,-2,-1,-1,-2,-2,-1,-1,-2,1,1,1,1,1,1,1],3)}
w0,n0 = base[sys.argv[1]]; top = int(sys.argv[2]); n = n0+1
P = 1073741633
while not (P % 8 == 1 and all(P % d for d in range(3, 32770, 2))): P -= 8
z = next(pow(x,(P-1)//8,P) for x in range(2,99) if pow(x,(P-1)//2,P) == P-1); inv = pow(z,-1,P)
A,Ai = (z,z),(inv,P-inv)
mul = lambda a,b: (a[0]*b[0]%P,(a[0]*b[1]+a[1]*b[0])%P)
d = tuple((-x-y)%P for x,y in zip(mul(A,A),mul(Ai,Ai)))
memo = {}
def step(st,g):
    a,b = (A,Ai) if g > 0 else (Ai,A); new = {}
    for m,p in st.items():
        x = mul(p,a); y = new.get(m,(0,0)); new[m] = ((x[0]+y[0])%P,(x[1]+y[1])%P)
        k = (m,abs(g))
        if k not in memo: memo[k] = apply_e(m,abs(g),n)
        m2,c = memo[k]; x = mul(p,b)
        if c: x = mul(x,d)
        y = new.get(m2,(0,0)); new[m2] = ((x[0]+y[0])%P,(x[1]+y[1])%P)
    return new
def low(st):
    r = (0,0)
    for m,p in st.items():
        if m not in memo: memo[m] = loops(m,n)
        for _ in range(memo[m]-1): p = mul(p,d)
        r = ((r[0]+p[0])%P,(r[1]+p[1])%P)
    return r
start = {tuple(list(range(n,2*n))+list(range(n))):(1,0)}
gens = [g for i in range(1,n) for g in (i,-i)]; hits = set(); tested = 0
c0 = components(w0,n0)[1]
for length in range(top+1):
    gs = [()]
    for _ in range(length): gs = [g+(x,) for g in gs for x in gens if not g or g[-1] != -x]
    for p in range(len(w0)):
        w = w0[p:]+w0[:p]; st = start
        for x in w: st = step(st,x)
        for g in gs:
            s1 = st
            for x in g: s1 = step(s1,x)
            for s in gens:
                if g and abs(g[-1]) == abs(s): continue
                full = w+list(g)+[s]+[-x for x in reversed(g)]
                cc,c1 = components(full,n)
                if c1 != c0 or cc.count(cc[n-1]) == 1: continue   # the band must join the new circle to L
                s2 = step(s1,s)
                for x in reversed(g): s2 = step(s2,-x)
                tested += 1
                r = low(s2); assert r[0] == 0
                if r[1]:
                    v = jones(full,n); o,quo = order_and_quotient(v); assert o == 1
                    key = show(v)
                    if key in hits: continue
                    hits.add(key); print(len(full),'letters',full,'order',o,'limit',at_i(quo),'H1',homology(full,n),'V =',key,flush=True)
    print('done: band words g of length',length,'tested so far',tested,flush=True)
    if hits: break
