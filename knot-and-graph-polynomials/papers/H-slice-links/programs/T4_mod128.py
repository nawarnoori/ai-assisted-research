"""Theorem C modulo 128 on the author's own links with (M) and at least 3 components (outputs of T1_w)."""
import sys,re
from collections import Counter
from itertools import combinations
for fn in sys.argv[1:]:
    C=Counter()
    for l in open(fn):
        if '|' not in l: continue
        h,v=l.split('|'); x=dict(y.split(':') for y in v.split())
        if any(b.startswith('pole') for b in x.values()): C['pole']+=1; continue
        x={k:int(b) for k,b in x.items()}; F=max(x,key=len); n=len(F)
        if n<3: continue
        p=1
        for c in F: p*=x[c]
        if any(a+b not in x for a,b in combinations(F,2)): C['pairs missing']+=1; continue
        d=x[F]-p; s=sum(x[a+b]-x[a]*x[b] for a,b in combinations(F,2)); k='%d comp '%n
        C[k+'links']+=1; C[k+'different']+=d!=s; C[k+'fail 64']+=(d-s)%64!=0; C[k+'fail 128']+=(d-s)%128!=0; C[k+'fail 256']+=(d-s)%256!=0
    if C: print(fn,dict(C))
