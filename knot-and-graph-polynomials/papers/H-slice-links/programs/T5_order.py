"""Direct test of Lemma 3: (t-1)^(2|S|) divides Y_S for all S; also the exact order for |S|=c, and Milnor numbers of the generated links (length<=5) as a check of the generators."""
import sys
argv=sys.argv;fams=argv[1].split(',');n=int(argv[2])
from T5_lib import *
import T5_milnor as TM
src=open(HERE+'/T5_test.py').read().split('cnt=collections.Counter()')[0]
for f in fams:
    sys.argv=['x',f,'0','5'];g={};exec(src,g)
    evs=[g['gen']() for _ in range(n)];items=[];meta=[]
    for q,ev in enumerate(evs):
        c=trace(ev)[0]
        for r in range(1,c+1):
            for S in itertools.combinations(range(c),r):
                e=sub(ev,S);nm='%d_%s'%(q,'.'.join(map(str,S)));items.append((nm,e));meta.append((nm,q,S,link_data(e)[1]))
    br=brackets(items);Wd={(q,S):W(jones(br[nm],w),len(S)) for nm,q,S,w in meta};bad=0;hist={};mil=0
    for (q,S),_ in Wd.items():
        Y={}
        for r in range(0,len(S)+1):
            for T in itertools.combinations(S,r):
                for e,x in (Wd[(q,T)] if T else {0:1}).items(): Y[e]=Y.get(e,0)+(-1)**(len(S)-r)*x
        Y={e:x for e,x in Y.items() if x};k=0
        while Y:
            Y2=divide(Y,{2:1,0:-1})
            if Y2 is None: break
            Y=Y2;k+=1
        if Y:
            bad+=(k<2*len(S));hist[(len(S),k)]=hist.get((len(S),k),0)+1
    for ev in evs[:25]:
        if len(ev)<160: mil+=1;assert TM.first(ev,4) is None
    print(f,n,'links; violations of Lemma 3:',bad,'; number of nonzero Y_S by (|S|, order at t=1):',dict(sorted(hist.items())),'; links whose Milnor numbers of length <=5 were computed and vanish:',mil,flush=True)
