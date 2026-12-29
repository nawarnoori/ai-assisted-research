"""Rule on the output of T1_w: for every two-component link with lk 0 and V_L(-1)=0, W-v = 4mu(1122) mod 32, 4|mu.
mu(1122) from the Magnus expansion of a longitude (degree 3), for all links with W!=v and a sample of the others. argv: name sample"""
import sys,random
from collections import Counter
from M1_lib import *
rnd=random.Random(5); f=sys.argv[1]; sm=float(sys.argv[2]); C=Counter(); Z=Counter(); out={}
for l in open(f+'.out'):
    h,v=l.split('|'); t=h.split()
    if t[2]!='2': continue
    if t[-1]!='1': C['lk != 0']+=1; continue
    x=dict(y.split(':') for y in v.split())
    if x['01'].startswith('pole'): C['lk 0, V(-1) != 0']+=1; continue
    out[t[0]]=(int(x['01']),int(x['0'])*int(x['1']))
seen=set()
for l in open(f+'.links'):
    tag,rest=l.split(' ',1)
    if tag not in out: continue
    if rest in seen: C['repeated diagram']+=1; continue
    seen.add(rest); W,v=out[tag]; C['lk 0, V(-1)=0']+=1; C['W != v']+=W!=v
    if W==v and rnd.random()>sm: continue
    ev=parse(l)[1]; L=Link(ev); S=strings(ev,L)
    if not S: C['no place to cut']+=1; continue
    l1,l2=magnus(ev,rnd.choice(S),3,L); m=l1.get('221',0); assert m==l2.get('112',0) and all(len(k) in (0,3) for k in l1)
    C['mu computed']+=1; C['mu != 0']+=m!=0; C['mu = 4 mod 8']+=m%8==4
    if m%4 or (W-v-4*m)%32: C['COUNTEREXAMPLE']+=1; print('COUNTEREXAMPLE',tag,W,v,m)
    Z['mu mod 16 = %d, W-v mod 128 = %d'%(m%16,(W-v)%128)]+=1
print(f,dict(C)); 
for k in sorted(Z): print('  ',k,Z[k])
