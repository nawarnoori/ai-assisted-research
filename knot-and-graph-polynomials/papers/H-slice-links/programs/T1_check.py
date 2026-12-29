"""Reads outputs of T1_w and tests the congruences. argv: files"""
import sys,re
from collections import Counter
from math import isqrt
for fn in sys.argv[1:]:
    n=pairs=pole=0; bad=Counter(); mod8=Counter(); D=Counter(); Dn=Counter(); trip=0; sq=neg=0; nontriv=set(); nontrivknots=0; multi=0; full=Counter(); poleex=[]; ex={}
    for l in open(fn):
        h,v=l.split('|'); t=h.split(); mu=int(t[2]); val={}; n+=1
        for x in v.split():
            k,a=x.split(':'); val[k]=None if a.startswith('pole') else int(a)
        if t[-1]!='1': bad['lk']+=1; continue
        if None in val.values(): pole+=1; poleex.append(t[0]); 
        F=''.join(map(str,range(mu)))
        P=lambda k: __import__('math').prod(val[i] for i in k)
        for k in val:
            if len(k)==2 and val[k] is not None:
                pairs+=1; d=val[k]-P(k); D[d%32 if d%32 else ('0 mod 32, odd multiple' if d%64 else '0 mod 64')]+=1
                if d%32: ex.setdefault(d%32,t[0]+' '+k)
                if d: nontriv.add(t[0])
        W=val[F]
        if W is None: continue
        if any(val[i]!=1 for i in F): nontrivknots+=1
        mod8[W%8]+=1; neg+=W<0; sq+=W>0 and isqrt(W)**2==W
        d=W-P(F); full[d%32]+=1
        if mu>=3 and None not in val.values():
            multi+=1; s=sum(val[k]-P(k) for k in val if len(k)==2)
            if (d-s)%64: bad['mod64 formula']+=1
            # Y_S for triples
            for k in val:
                if len(k)==3:
                    trip+=1; a,b,c=k; Y=val[k]-val[a+b]-val[a+c]-val[b+c]+val[a]+val[b]+val[c]-1
                    if Y%64: bad['Y3 mod 64']+=1
                    Dn['Y3/64 odd' if Y%128 else 'Y3/64 even']+=1
    print(fn,'links',n,'| some sublink with pole',pole,poleex[:3],'| pairs',pairs,'W2-V1V2:',dict(D),'| links with a non-trivial pair',len(nontriv),'| with a component V(-1)!=1:',nontrivknots,
      '\n   full link W-prod mod 32:',dict(full),'| W mod 8:',dict(sorted(mod8.items())),'| squares',sq,'negative',neg,'| >=3 comp.',multi,'triples',trip,dict(Dn),'| failures',dict(bad),'| examples',ex)
