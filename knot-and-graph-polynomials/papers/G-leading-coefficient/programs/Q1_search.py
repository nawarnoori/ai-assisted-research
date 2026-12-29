"""Search for short braid words whose closure has at least 3 components, nullity 1 and order of V at t=-1 at least 2.
Fast filter: V near t=-1 as a truncated power series modulo a prime; every hit is recomputed exactly with Q1_lib.
Usage: Q1_search.py <strands> <longest word>"""
import sys, numpy as np
from Q1_lib import *
n, top = int(sys.argv[1]), int(sys.argv[2])
P = 1073741633
while not (P % 8 == 1 and all(P % d for d in range(3, 32770, 2))): P -= 8
z = next(pow(x,(P-1)//8,P) for x in range(2,99) if pow(x,(P-1)//2,P) == P-1)   # primitive 8th root of 1
inv = pow(z,-1,P)
# A = z(1+h), kept modulo h^3; 1/A = z^-1 (1-h+h^2)
A = np.array([z,z,0],dtype=np.int64); Ai = np.array([inv,-inv,inv],dtype=np.int64) % P
def mul(a,b):
    c = np.zeros(np.broadcast_shapes(a.shape,b.shape),dtype=np.int64)
    for i in range(3):
        for j in range(3-i): c[...,i+j] = (c[...,i+j]+a[...,i]*b[...,j]) % P
    return c
d = (-mul(A,A)-mul(Ai,Ai)) % P
start = tuple(list(range(n,2*n))+list(range(n)))
idx, todo = {start:0}, [start]; act = {}
while todo:
    m = todo.pop()
    for i in range(1,n):
        m2,c = apply_e(m,i,n)
        if m2 not in idx: idx[m2] = len(idx); todo.append(m2)
        act[idx[m],i] = (idx[m2],c)
T = len(idx)
E = np.zeros((n,T,T,3),dtype=np.int64)
for (a,i),(b,c) in act.items(): E[i,a,b] = d if c else np.array([1,0,0])
G = {}
I = np.zeros((T,T,3),dtype=np.int64); I[range(T),range(T),0] = 1
for i in range(1,n):
    G[i] = (mul(I,A)+mul(E[i],Ai)) % P; G[-i] = (mul(I,Ai)+mul(E[i],A)) % P
clos = np.zeros((T,3),dtype=np.int64)
for m,k in idx.items():
    x = np.array([1,0,0],dtype=np.int64)
    for _ in range(loops(m,n)-1): x = mul(x,d)
    clos[k] = x
def step(S,g):
    R = np.zeros_like(S)
    for i in range(3):
        for j in range(3-i):
            H = G[g][:,:,j]
            for k in range(T): R[:,:,i+j] = (R[:,:,i+j]+S[:,k,i][:,None]*H[k][None,:]) % P
    return R
def low(S):
    out = np.zeros((len(S),3),dtype=np.int64)
    for i in range(3):
        for j in range(3-i):
            for k in range(T): out[:,i+j] = (out[:,i+j]+S[:,k,i]*clos[k,j]) % P
    return out
gens = [g for i in range(1,n) for g in (i,-i)]
seen = {}; count = [0,0]
def rec(words,S,depth):
    r = low(S); count[0] += len(S); count[1] += int(((r[:,0] == 0) & (r[:,1] == 0)).sum())
    for k in np.nonzero((r[:,0] == 0) & (r[:,1] == 0))[0]:
        w = list(words[k])
        if len({abs(g) for g in w}) < n-1 or components(w,n)[1] < 3: continue
        nu,tors = homology(w,n)
        if nu != 1: continue
        v = jones(w,n); o,_ = order_and_quotient(v); assert o >= 2
        key = (len(w),show(v))
        if key not in seen:
            seen[key] = w; print(len(w),'crossings',w,'strands',n,'components',components(w,n)[1],'order',o,'H1',(nu,tors),'linking',linking(w,n),'V =',show(v),flush=True)
    if depth == top: return
    # extend: start with sigma_1^(+-1) or a later letter, avoid cancelling pairs, order commuting letters
    nw,ns = [],[]
    for g in gens:
        keep = [k for k,w in enumerate(words) if not w or (w[-1] != -g and not (abs(g) < abs(w[-1])-1))]
        if not keep: continue
        nw += [words[k]+(g,) for k in keep]; ns.append(step(S[keep],g))
    ns = np.concatenate(ns)
    for a in range(0,len(nw),20000): rec(nw[a:a+20000],ns[a:a+20000],depth+1)
S0 = np.zeros((1,T,3),dtype=np.int64); S0[0,0,0] = 1
for g in gens:
    if g > 0: rec([(g,)],step(S0,g),1)      # up to mirror image the first letter is positive
print('finished: strands',n,'all words up to length',top,'; words tested',count[0],', of order at least 2 (any nullity)',count[1])
