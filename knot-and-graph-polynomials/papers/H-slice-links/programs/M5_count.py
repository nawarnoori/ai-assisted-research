# Totals over the saved links, recomputed in Python from the saved numbers (mu eps1 eps2 W v1 v2 | word).
import glob,os
from collections import Counter
d=os.path.dirname(os.path.abspath(__file__)); words=set(); n=Counter(); mod=Counter(); ln=0
for f in sorted(glob.glob(d+'/M5_links_*.txt')):
    for l in open(f):
        a,w=l.rstrip('\n').split(' | ')
        if w in words: continue
        words.add(w); m,e1,e2,W,v1,v2=map(int,a.split()); v=v1*v2
        assert m%4==0 and (W-v-4*m)%32==0 and (e1+e2-m//4)%2==0
        n['all']+=1; n['mu=0' if m==0 else 'mu=4 mod 8' if m%8 else 'mu=0 mod 8, not 0']+=1; n['|mu|>=100']+=abs(m)>=100
        n['mu=0, both eps odd']+=(m==0 and e1%2==1); n['v not 1']+=v!=1
        x=w.split(); n['max crossings']=max(n['max crossings'],sum(c[0] in '+-' for c in x))
        if m==0: mod[(W-v)%128]+=1
print(dict(n)); print('mu=0: W-v mod 128',dict(mod))
