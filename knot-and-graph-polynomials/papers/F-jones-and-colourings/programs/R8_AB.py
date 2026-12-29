# Builds the links of Theorems A', B(1), B(2), B' for random groups and recomputes them as ONE closed braid each.
import random,sys,subprocess,collections
random.seed(int(sys.argv[2])); mode=sys.argv[1]; N=int(sys.argv[3]); BIN=sys.argv[4]
M=3**19*5**6*7**5*11; INF=99; T=10
CAPC={3:19,5:6,7:5}
def ev(items):
    s=''.join(f"x {n} "+' '.join(f"{i}:{m}" for i,m in w if m)+"\n" for n,w in items)
    out=subprocess.run([BIN],input=s,capture_output=True,text=True,check=True).stdout.splitlines()
    R=[]
    for l in out:
        _,c,h=l.split('|'); hs=[[] if x=='-' else [INF if y=='inf' else int(y) for y in x.split(',')] for x in h.split()]
        R.append(([int(x) for x in c.split()],dict(zip((3,5,7,11),hs))))
    assert len(R)==len(items); return R
def v(x,p):
    cap=CAPC[p]; x%=p**cap
    if x==0: return INF
    k=0
    while x%p==0: x//=p;k+=1
    return k
def vv(h,p):
    if h==0: return INF
    k=0
    while h%p==0: h//=p;k+=1
    return k
def group(r,primes,maxtot,inf=.25):  # chain of divisors, exponents bounded so that the total stays below the cap
    e=[1]; h=[]
    cur=1
    for i in range(r):
        for p in primes:
            z=random.random()
            if z<.35: cur*=p
            elif z<.42: cur*=p*p
        if random.random()<.2: cur*=random.choice([2,4,5,7,11])
        if cur>10**7: cur0=cur; break
        h.append(cur)
    while len(h)<r: h.append(0)
    if random.random()<inf:
        k=random.randrange(1,r+1)
        for i in range(r-k,r): h[i]=0
    return h
full3=[(1,1),(2,1)]*6; c5=[(1,1),(2,1),(3,1),(4,1)]*10
def shift(w,k): return [(i+k,m) for i,m in w]
def inv(w): return [(i,-m) for i,m in reversed(w)]
def base(j):   # a braid on 2j+1 strands with trivial action at t=-1 and v_3(c_j)=1
    if j==1: return full3
    if j==2: return c5
    n=2*j+1
    while True:
        W=[]
        for _ in range(30):
            w=[]
            for mu in range(j):
                g=[(random.randrange(1,n),random.choice([1,-1])) for _ in range(random.randrange(2,12))]
                w+=g+shift(c5,random.randrange(0,n-4))+inv(g)
            W.append((n,w))
        for (n,w),(c,h) in zip(W,ev(W)):
            assert all(x==INF for x in h[3]) and not any(c[:j])
            if v(c[j],3)==1: return w
def conn(n,w,ms): return n+len(ms),w+[(n+k,m) for k,m in enumerate(ms)]
st=collections.Counter(); bad=0
def fail(*a):
    global bad; bad+=1; print('FAIL',*a)
if mode=='Ap':
    J=[int(x) for x in sys.argv[5].split(',')]; maxn=int(sys.argv[6]); bases={j:[base(j) for _ in range(1 if j<3 else 3)] for j in J}
    for j in J: print('base braids j =',j,'letters',[len(w) for w in bases[j]])
    jobs=[]
    while len(jobs)<N:
        j=random.choice(J); r=random.randrange(2*j,maxn); h=group(r,[3],12)
        if sum(vv(x,3)>=1 for x in h)<2*j: continue
        jobs.append(dict(j=j,h=h,s=r-2*j,w=list(random.choice(bases[j])),n=2*j+1))
    for i in range(2*max(J)):            # Step 1, one generator after the other
        items=[];idx=[]
        for q in jobs:
            if i<2*q['j']:
                m=q['h'][q['s']+i]; items+=[(q['n'],q['w']+[(i+1,m)]),(q['n'],q['w']+[(i+1,-m)])]; idx.append((q,m))
        R=ev(items)
        for a,(q,m) in enumerate(idx):
            g=[v(R[2*a+b][0][q['j']],3)==1 for b in (0,1)]
            st['step 1: steps']+=1
            if not all(g): st['step 1: only one sign works']+=1
            if vv(m,3)>=2 and not all(g): fail('sign matters although 9 | m',q)
            if not any(g): fail('step 1',q); continue
            b=0 if g[0] and (random.random()<.5 or not g[1]) else 1
            q['w']=q['w']+[(i+1,m if b==0 else -m)]
    items=[]
    for q in jobs:
        q['ms']=[random.choice([-1,1])*x for x in q['h'][:q['s']]]
        a=conn(q['n'],q['w'],q['ms']); q['ms2']=q['ms'][:-1]+[-q['ms'][-1]] if q['ms'] else []
        items+=[a,conn(q['n'],q['w'],q['ms2'])]
    R=ev(items)
    for a,q in enumerate(jobs):
        j,h,s=q['j'],q['h'],q['s']; e=[vv(x,3) for x in h]; S=1+sum(e[:s]); st[f'j={j} groups']+=1
        c,H=R[2*a]; c2,_=R[2*a+1]
        for p in (3,5,7,11):
            if H[p]!=[vv(x,p) for x in h]: fail('H',p,H,h)
        if S>=19:
            st[f'j={j} prediction infinite or at the cap']+=1
            if v(c[j],3)!=INF: fail('inf',q)
            continue
        if len(set(e[:s]))>1: st[f'j={j} different finite exponents']+=1
        if INF in e: st[f'j={j} finite prediction, H infinite']+=1
        exc=(j==1 and s>=1 and e[s-1:s+2]==[1,1,1])
        if v(c[j],3)==S: pass
        elif exc and v(c2[j],3)==S: st['exceptional case: sign change needed']+=1
        else: fail('Ap',q,v(c[j],3),S)
        if exc: st['exceptional case: groups']+=1
        if j==1:   # Theorem B'
            use=c if v(c[j],3)==S else c2
            for p in (5,7):
                ep=[vv(x,p) for x in h]
                if sum(x>0 for x in ep)>=2:
                    E=sum(ep[:s])
                    if E<CAPC[p]: st["B': pairs (group,p) for the same link"]+=1; (v(use[1],p)==E) or fail("B'",q,p)
if mode=='B1':
    maxn=int(sys.argv[5]); jobs=[]
    while len(jobs)<N:
        r=random.randrange(2,maxn); j=random.randrange(1,r//2+1); h=group(r,random.choice([[5],[7],[5,7],[5,7]]),6); s=r-2*j
        if not any(sum(vv(x,p)>=1 for x in h)>=2*j for p in (5,7)): continue
        w=[]
        for a in range(j): w+=shift(full3,2*a)+[(2*a+1,h[s+2*a]),(2*a+2,h[s+2*a+1])]
        jobs.append((j,h,s,conn(2*j+1,w,h[:s])))
    for (j,h,s,L),(c,H) in zip(jobs,ev([q[3] for q in jobs])):
        for p in (3,5,7,11):
            if H[p]!=[vv(x,p) for x in h]: fail('H',p,H,h)
        for p in (5,7):
            e=[vv(x,p) for x in h]
            if sum(x>0 for x in e)<2*j: continue
            S=sum(e[:s]); st[f'B(1) j={j} pairs (group,p)']+=1
            if S>=CAPC[p]:
                st[f'B(1) j={j} infinite or at the cap']+=1
                if v(c[j],p)!=INF: fail('B1 inf',h,j)
            else:
                if v(c[j],p)!=S: fail('B1',h,j,p)
                if len(set(e[:s]))>1: st[f'B(1) j={j} different finite exponents']+=1
                if INF in e: st[f'B(1) j={j} finite prediction, H infinite at p']+=1
if mode=='B2':
    maxn=int(sys.argv[5]); jobs=[]
    while len(jobs)<N:
        p=random.choice([5,7]); r=random.randrange(1,maxn); h=group(r,[p],6); 
        if random.random()<.5: h=[1]*random.randrange(0,r)+h; h=h[:r]
        h=sorted(h,key=lambda x:(x==0,x)); d=sum(vv(x,p)>=1 for x in h); g=d//2; s=r-2*g; w=[]
        for a in range(g): w+=shift(full3,2*a)+[(2*a+1,h[s+2*a]),(2*a+2,h[s+2*a+1])]
        jobs.append((p,h,d,conn(2*g+1,w,h[:s])))
    for (p,h,d,L),(c,H) in zip(jobs,ev([q[3] for q in jobs])):
        if H[p]!=[vv(x,p) for x in h]: fail('H',p,H,h)
        j0=(d+1)//2
        if any(x%p for x in c[:j0]) or c[j0]%p==0: fail('B2 order',h,p,c)
        for k in range(0,T-j0):
            j=j0+k
            if 2*j<=d: continue
            ok=[];z=list(c)
            for i in range(k+1):
                ok.append(z[j]%p!=0); z=[(-z[a]+(z[a-1] if a else 0))%M for a in range(T)]   # times t=x-1
            st[f'B(2) d={d} pairs (group,j)']+=1; st['B(2) i=0 is not enough']+=(not ok[0])
            if not any(ok): fail('B2',h,p,j)
print('mode',mode,'groups',len(jobs),'failures',bad)
for k in sorted(st): print(' ',k,st[k])
