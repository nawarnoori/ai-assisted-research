# Paper A uses this for the tests of the criteria for periodic knots on powers of braids (made by a referee). How to run it: see README.md of the paper folder.
"""Referee J: the remark on periodic knots, tested on closures of beta^p (own diagrams, own bracket)."""
from J_common import *
import random
random.seed(5)
def closure(word, n):
    """crossings of the closed braid; generator i>0 positive. Slots are read clockwise from an incoming/outgoing lower end."""
    lab = list(range(n)); nxt = n; cr = []
    for g in word:
        i = abs(g)-1; x, y = lab[i], lab[i+1]; u, v = nxt, nxt+1; nxt += 2      # x,y below; u,v above (u left)
        cr.append((x, u, v, y) if g > 0 else (y, x, u, v)); lab[i], lab[i+1] = u, v
    par = list(range(nxt)); 
    def f(a):
        while par[a] != a: a = par[a]
        return a
    loops = 0
    for i in range(n):
        a, b = f(lab[i]), f(i)
        if a == b: loops += 1
        else: par[a] = b
    return [tuple(f(a) for a in c) for c in cr], loops
print("closure of s1^3:", jones(closure([1,1,1], 2)[0:2]) if False else jones(closure([1,1,1],2)))
def cyc(word, n):
    p = list(range(n))
    for g in word: i = abs(g)-1; p[i], p[i+1] = p[i+1], p[i]
    k, c = p[0], 1
    while k: k = p[k]; c += 1
    return c == n
def red(v, p, N):
    r = {}
    for k, c in v.items(): r[k % N] = (r.get(k % N, 0) + c) % p
    return {k: c for k, c in r.items() if c}
def lhs(l):  # (t^(l/2)+t^(-l/2))/(t^(1/2)+t^(-1/2)), l odd: alternating sum
    return {j: (-1)**((l-1)//2 - j) for j in range(-(l-1)//2, (l-1)//2+1)}
for p, strands, L, N in ((3,(2,3,4,5,6),9,60),(5,(2,3,4,5,6),7,40),(7,(2,3,4,5),6,30)):
    odd = even = okodd = okeven = triv = 0; lam = set()
    for n in strands:
        for _ in range(N):
            w = [random.choice([1,-1])*random.randrange(1, n) for _ in range(random.randrange(n-1, L+1))]
            if not cyc(w*p, n): continue
            v = jones(closure(w*p, n)); d = sum(c*(-1)**k for k, c in v.items())
            if n % 2: odd += 1; okodd += red(v, p, p) == red(lhs(n), p, p)
            else: even += 1; okeven += d % p == 0
            if mod(v, p) == ONE: triv += 1; lam.add(n)
    print("p =", p, ": odd linking number", odd, "cases, formula of step 2 holds in", okodd, "; even", even, "cases, p | det in", okeven, "; V = 1 modulo p on n > 1 strands:", triv, lam)
def torus(p, q):  # V of T(p,q)
    s = (p-1)*(q-1)//2; num = {}
    for k, c in ((0,1),(p+1,-1),(q+1,-1),(p+q,1)): num[k] = num.get(k,0)+c
    out = {}
    while any(num.values()):
        k = min(x for x in num if num[x]); c = num[k]; out[k+s] = c; num[k] = 0; num[k+2] = num.get(k+2,0)+c
    return out
assert torus(3,5) == {4:1,6:1,10:-1}
for p in (3,5,7,11,13): v = torus(p, p-1); print("T(%d,%d): V = 1 modulo (p, t^p-1):" % (p,p-1), red(v,p,p) == ONE, "; V = 1 modulo p:", mod(v,p) == ONE)
for p in (3,5,7,11,13):
    allowed = [l for l in range(1, 4*p, 2) if red(lhs(l), p, p) == ONE]; print("p =", p, ": odd linking numbers allowed by step 2:", allowed)
