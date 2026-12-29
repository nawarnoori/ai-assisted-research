"""Links with V_L(-1)=0 and linking number != 0: does W-v depend modulo 32 on lk and lambda = a3-lk(a2(K1)+a2(K2)) (Kirk-Livingston)? argv: file"""
import sys
from collections import defaultdict
from M1_check import *
T=defaultdict(lambda:defaultdict(int)); out={}
for l in open(sys.argv[1]+'.out'):
    h,v=l.split('|'); t=h.split()
    if t[2]=='2' and t[-1]=='0' and 'pole' not in v: x=dict(y.split(':') for y in v.split()); out[t[0]]=(int(x['01']),int(x['0'])*int(x['1']))
n=0
for l in open(sys.argv[1]+'.links'):
    tag,ev=parse(l)
    if tag not in out: continue
    L=Link(ev); k=L.lk()[0][1]; W,v=out[tag]; T[k][(W-v)%32]+=1; n+=1
print(n)
for k in sorted(T): print('lk',k,'(W-v) mod 32:',dict(T[k]))
