"""usage: python3 T5_test.py family number seed   -- families see below; (M) holds by construction except in 'control' and 'twbing'"""
import sys,random,collections
from T5_lib import *
from math import prod
fam,N,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);rnd=random.Random(seed)
def word(n,L): return [rnd.choice((1,-1))*rnd.randint(1,n-1) for _ in range(L)]
def ribbon(n,mu,L):
    while True:
        w=[]
        for _ in range(n-mu):
            c=word(n,rnd.randint(0,L));w+=c+[rnd.choice((1,-1))*rnd.randint(1,n-1)]+[-x for x in reversed(c)]
        # free reduction
        r=[]
        for x in w:
            if r and r[-1]==-x: r.pop()
            else: r.append(x)
        ev=braid(n,r)
        if trace(ev)[0]==mu: return ev
def pure(n,L,mu,lkzero=False):
    while True:
        ev=braid(n,word(n,L+rnd.randint(0,1)));c,_,lk=link_data(ev)
        if c==mu and (not lkzero or all(lk[i][j]==0 for i in range(c) for j in range(c) if i!=j)): return ev
def boundary():
    """two disjoint genus-1 surfaces: 4 bands, cores = 4 nested arcs, a random braid on 8 strands, ends a b a b | c d c d"""
    while True:
        w=word(8,rnd.randint(8,22));cur=[0,1,1,0,2,3,3,2]
        for x in w: i=abs(x)-1;cur[i],cur[i+1]=cur[i+1],cur[i]
        # finish by a permutation braid with random signs to the pattern
        tgt=[0,1,0,1,2,3,2,3];tail=[]
        for i in range(8):
            j=next(j for j in range(i,8) if cur[j]==tgt[i])
            for q in range(j,i,-1): tail.append(rnd.choice((1,-1))*q);cur[q-1],cur[q]=cur[q],cur[q-1]
        ev=[('u',0),('u',1),('u',4),('u',5)]
        # band twisting: add random full twists on some bands
        core=ev+[('+' if x>0 else '-',abs(x)-1) for x in w+tail]
        out=[('u',0),('u',1),('u',2),('u',3),('u',8),('u',9),('u',10),('u',11)]
        for x in w+tail:
            p=2*(abs(x)-1);k='+' if x>0 else '-';out+=[(k,p+1),(k,p),(k,p+2),(k,p+1)]
        # blackboard framings are changed by random full twists; at least one band per surface gets a small framing
        full=core+[('+',1),('+',5)]
        for b,pos in ((0,0),(1,2),(2,8),(3,10)):
            t=rnd.randint(-3,3)
            if t: out+=fulltwist(2,pos,t)
        out+=[('n',1),('n',2),('n',3),('n',0)]+[('n',1),('n',2),('n',3),('n',0)]
        # the caps: after removing (1,2) the old (3,4) is at (1,2), so all three inner caps are at 1
        out=out[:-8]+[('n',1),('n',1),('n',1),('n',0)]*2
        if trace(out)[0]==2: return out
def gen():
    if fam=='rib2': n=rnd.choice((3,4,4,5));return ribbon(n,2,14 if n<5 else 9)
    if fam=='rib3': n=rnd.choice((4,5,5,6));return ribbon(n,3,12)
    if fam=='rib4': n=rnd.choice((5,6,6,7));return ribbon(n,4,11)
    if fam=='bdry': return boundary()
    if fam in('wh2','wh3','wh4'):
        mu=int(fam[2]);n=rnd.choice({2:(2,3,3),3:(3,3,4),4:(4,)}[mu]);ev=pure(n,rnd.randint(2,9)+(mu>2)*3+(mu>3)*3,mu)
        fr={i:rnd.randint(-2,2) for i in range(mu)};return double(ev,range(mu),rnd,fr,1)
    if fam=='bing2':
        n=rnd.choice((2,3,3,4));e=rnd.choice('+-');return double(pure(n,rnd.randint(3,9),1),[0],rnd,0,2,[e,'-' if e=='+' else '+'])
    if fam in('bing3','whrib'):
        ev=ribbon(rnd.choice((3,4)),2,6);i=rnd.randint(0,1);e=rnd.choice('+-')
        return double(ev,[i],rnd,0,2,[e,'-' if e=='+' else '+']) if fam=='bing3' else double(ev,[i],rnd,rnd.randint(-2,2),1)
    if fam in('inf2','inf3','inf4'):
        mu=int(fam[3]);ev=ribbon(mu+rnd.choice((1,2)) if mu<4 else 5,mu,9)
        n=sum(k=='u' for k,_ in ev);K,wr=longknot(rnd,rnd.randint(3,8));m=rnd.choice((2,2,3)) if n>2 else 2
        t=rnd.randint(n-1,len(ev)-n-1);return infect(ev,t,rnd.randint(0,n-m),m,K,wr)
    if fam=='twbing':
        n=rnd.choice((2,3));ev=pure(n,rnd.randint(2,5),1);e=rnd.choice('+-');return double(ev,[0],rnd,rnd.choice([x for x in range(-16,17) if x]),2,[e,'-' if e=='+' else '+'])
    if fam=='control2': return pure(rnd.choice((3,4,5)),rnd.randint(8,18),2,True)
    if fam=='control3': return pure(rnd.choice((3,4,5)),rnd.randint(9,18),3,True)
cnt=collections.Counter();seen=set();diag=set()
batch=[]
def flush():
    for ev,r in zip(batch,analyse(batch)):
        c,w,lk=link_data(ev);full=tuple(range(c));cnt['links']+=1
        if any(lk[i][j] for i in range(c) for j in range(c) if i!=j): cnt['LINKING']+=1;continue
        if any(v is None for v in r.values()):
            cnt['W not Laurent']+=1;continue
        pr=prod(r[(i,)] for i in full);d=r[full]-pr;cnt['W odd']+=r[full]%2
        cnt['nontrivial']+=(d!=0);cnt['distinct (W,prod)']=0;seen.add((r[full],tuple(sorted(r[(i,)] for i in full))))
        cnt['diff exactly 32 mod 64']+=(d%64==32);cnt['FAIL mod16']+=(d%16!=0);cnt['FAIL mod32']+=(d%32!=0)
        if d%32: print('fail32',r,text('x',ev) if fam not in('control2','control3','twbing') else '')
        cnt['W=1 mod 8']+=(r[full]%8==1)
        if c>2:
            s=sum(r[(i,j)]-r[(i,)]*r[(j,)] for i in full for j in full if i<j)
            cnt['C nontrivial']+=(d!=s);cnt['FAIL C mod64']+=((d-s)%64!=0);cnt['C differs mod 128']+=((d-s)%128!=0)
            if (d-s)%64: print('failC',r)
    batch.clear()
for _ in range(N):
    ev=gen()
    if tuple(ev) in diag: cnt['repeated diagrams (skipped)']+=1;continue
    diag.add(tuple(ev));batch.append(ev)
    if len(batch)==200: flush()
if batch: flush()
cnt['distinct (W,prod)']=len(seen)
print(fam,N,'seed',seed,dict(cnt),flush=True)
