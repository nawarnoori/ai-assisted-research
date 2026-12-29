"""Test of the repaired Section 4. omega: a fixed string link with m=mu(1122)=1. For string links sigma with linking number 0:
 (a) is the degree 4 (5) part of the longitudes a Lie element? (expected: no, if m != 0)
 (b) A_k(sigma)=m A_k(omega), B_k likewise, k=3,4
 (c) (P,Q)=(A_5-m A_5(omega), B_5-m B_5(omega)) : both Lie (Dynkin's criterion) and [X1,P]+[X2,Q]=0
 (d) S_4(P)=P[12222]+Q[21111] mod 2, and if 4|m the same for A_5,B_5
Families: random words (det arbitrary) and string links of determinant 0 cut from the braids of M1_ctlnt.links. argv: count seed"""
import sys,random
from collections import Counter
from M1_check import *
from M3_open import opened
def br(a,b):
    r={}
    for x,v in a.items():
        for y,w in b.items(): r[x+y]=r.get(x+y,0)+v*w; r[y+x]=r.get(y+x,0)-v*w
    return {k:v for k,v in r.items() if v}
def comb(a,b,c):
    r={k:a.get(k,0)+c*b.get(k,0) for k in set(a)|set(b)}; return {k:v for k,v in r.items() if v}
memo={}
def dyn(w):
    if w not in memo: memo[w]={w:1} if len(w)==1 else br(dyn(w[:-1]),{w[-1]:1})
    return memo[w]
def lie(p,n):
    r={}
    for w,v in p.items(): r=comb(r,dyn(w),v)
    return r=={k:n*v for k,v in p.items()}
part=lambda l,n:{k:v for k,v in l.items() if len(k)==n}
def lon(ev):
    L=stringtype(ev)
    if L is None: return None
    full=[('u',0),('u',1)]+ev+[('n',1),('n',0)]; cut=next(x for x in strings(full,L) if x[0]==2); return magnus(full,cut,5,L)
def main():
    rnd=random.Random(int(sys.argv[2])); N=int(sys.argv[1]); C=Counter(); om=None; pool=[]
    while len(pool)<N:
        l=lon(rand(rnd.randint(8,22),rnd))
        if l is None: continue
        if l[0].get('221',0)==0 and rnd.random()<.8: continue
        pool.append(('random',l))
        if om is None and l[0].get('221',0)==1: om=l
    for line in open('M1_ctlnt.links'):
        w=[int(x) for x in line.split()[0].split(':')[1].split(',')]; n=max(map(abs,w))+1
        for i in range(n-1):
            for ww in (w,[-x for x in w]):
                l=lon(opened(ww,n,i))
                if l: pool.append(('det 0',l))
    for f,(a,b) in pool:
        m=a.get('221',0); assert m==b.get('112',0); t=lambda s:C.update([(f,s)]); t('all'); 
        if m: t('m != 0'); t('A4 Lie: %s'%lie(part(a,4),4)); t('A5 Lie: %s'%lie(part(a,5),5))
        for k in (3,4):
            assert not comb(part(a,k),part(om[0],k),-m) and not comb(part(b,k),part(om[1],k),-m)
        P,Q=comb(part(a,5),part(om[0],5),-m),comb(part(b,5),part(om[1],5),-m)
        assert lie(P,5) and lie(Q,5) and not comb(br({'1':1},P),br({'2':1},Q),1); t('(P,Q) != 0') if P or Q else None
        S=lambda p:sum(v for w,v in p.items() if w[-1]=='2'); g=lambda p,q:(S(p)-p.get('12222',0)-q.get('21111',0))%2
        assert g(P,Q)==0
        if m%4==0: assert g(part(a,5),part(b,5))==0; t('4 | m'); t('4 | m, eps1+eps2 odd') if (a.get('12222',0)+b.get('21111',0))%2 else None
    for k in sorted(C): print(*k,C[k])
    print('no failure of (b), (c), (d)')
main()
