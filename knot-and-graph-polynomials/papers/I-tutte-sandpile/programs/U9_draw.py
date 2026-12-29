"""Builds a sweep drawing as in Lemma 2 for a GIVEN plane graph: vertices are upright bars (x = rank in an st-order,
heights from the dual order), root = left half-plane. Then edges are deleted, doubled, and loops added as a fold of the boundary.
Output: word | number of vertices | edges of the given graph."""
import random, sys
rnd=random.Random(5)
def tri(v):
    F=[(0,1,2),(0,2,1)]
    for x in range(3,v):
        a,b,c=F.pop(rnd.randrange(len(F))); F+=[(a,b,x),(b,c,x),(c,a,x)]
    for _ in range(2*v):
        S={frozenset((f[k],f[(k+1)%3])) for f in F for k in range(3)}
        i=rnd.randrange(len(F)); k=rnd.randrange(3); a,b,c=F[i][k],F[i][(k+1)%3],F[i][(k+2)%3]
        j=next(j for j in range(len(F)) if any((F[j][l],F[j][(l+1)%3])==(b,a) for l in range(3)))
        e=next(z for z in F[j] if z not in(a,b))
        if e==c or frozenset((e,c)) in S: continue
        for z in sorted((i,j),reverse=True): F.pop(z)
        F+=[(a,e,c),(e,b,c)]
    return F
def draw(v,F):
    left={(f[k],f[(k+1)%3]):i for i,f in enumerate(F) for k in range(3)}
    out=rnd.randrange(len(F)); s,t=rnd.sample(F[out],2)
    adj={x:{b for a,b in left if a==x} for x in range(v)}
    while True:
        mid=[x for x in range(v) if x not in(s,t)]; rnd.shuffle(mid); o=[s]+mid+[t]; rk={x:i for i,x in enumerate(o)}
        if all(x in(s,t) or any(rk[y]<rk[x] for y in adj[x]) and any(rk[y]>rk[x] for y in adj[x]) for x in range(v)): break
    E=[(a,b) for a,b in left if rk[a]<rk[b]]; L,Rr='S','T'
    arcs=[(L if left[e]==out else left[e], Rr if left[e[::-1]]==out else left[e[::-1]]) for e in E]
    d={}
    def depth(f):
        if f not in d: d[f]=max([depth(a)+1 for a,b in arcs if b==f],default=0)
        return d[f]
    h=[depth(a)+rnd.random()*1e-3 for a,b in arcs]
    return o,rk,sorted(zip(h,E))
def word(v,o,rk,HE):
    keep=[(h,e) for h,e in HE if rnd.random()<0.85]; ed=[]
    for h,e in keep:
        for i in range(rnd.choice([1,1,1,1,2])): ed.append((h+i*1e-7,e))
    s={0}
    for _ in range(v): s|={y for _,(a,b) in ed for x,y in((a,b),(b,a)) if x in s}
    if len(s)<v: return None
    ev=[(h,1,rk[a],rk[b]) for h,(a,b) in ed]
    for x in range(1,v):
        hs=[h for h,_,a,b in ev if _==1 and x in(a,b)]
        ev+=[(min(hs)-1e-9*rnd.random(),0,x,0),(max(hs)+1e-9*rnd.random(),2,x,0)]
    ev.sort(); act=[0]; W=[]; G=[]
    for h,k,a,b in ev:
        if k==0: act.append(a); act.sort(); W.append('c%d'%(2*act.index(a)))
        elif k==2: W.append('k%d'%(2*act.index(a))); act.remove(a)
        else:
            i=act.index(a); assert act[i+1]==b,'edge crosses a bar'
            W.append('e%d'%(2*i+1)); G.append((a,b))
        if rnd.random()<0.04:
            i=rnd.randrange(len(act)); p=2*i+1; W+=['c%d'%(p+1),'e%d'%p,'k%d'%p]; G.append((act[i],act[i]))
    return W,G
n=0
while n<int(sys.argv[1]):
    v=rnd.choice([4,5,5,6,6,6]); w=word(v,*draw(v,tri(v)))
    if w is None or len(w[1])>13: continue
    print(' '.join(w[0]),'|',v,'|',' '.join('%d-%d'%e for e in w[1])); n+=1
for s in ["|1|","c2 e1 k1|1|0-0","c2 e1 k2|2|0-1","e1","c1 k2|1|","c2 e1 e1 k2|2|0-1 0-1","c2 e1 c4 e3 k4 k2|3|0-1 1-2","c2 c2 e1 e1 k1 k3|2|0-0"]:
    if '|' in s and s not in("c2 c2 e1 e1 k1 k3|2|0-0",): print(s)
