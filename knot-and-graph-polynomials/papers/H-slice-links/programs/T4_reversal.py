"""Test of the inverse of a string link up to concordance. A random n-string link tau is written as a word (events u,n,+,-) between n points
at the bottom and n points at the top. Three candidates for the second factor:
 bar  : image under z -> 1-z (word reversed, u<->n, '+'<->'-'), strands oriented upwards again, i.e. orientation reversed after the reflection;
 rot  : tau turned upside down by a rotation (word reversed, u<->n, signs kept): NOT an inverse, a control;
 vert : mirror image in the plane of the diagram ('+'<->'-', word not reversed), which keeps the upward orientation: NOT an inverse, a control.
Prints the closures of tau*candidate in the format of T1_w. argv: count"""
import sys,random
sys.path.insert(0,'.'); from S2_links import Link
rnd=random.Random(4); N=int(sys.argv[1]); fl={'u':'n','n':'u','+':'-','-':'+'}
def rand(n):
    ev=[]; m=n
    for _ in range(rnd.randint(5,14)):
        r=rnd.random()
        if r<.15 and m<n+4: ev.append(('u',rnd.randint(0,m))); m+=2
        elif r<.3 and m>n: ev.append(('n',rnd.randint(0,m-2))); m-=2
        else: ev.append((rnd.choice('+-'),rnd.randint(0,m-2)))
    while m>n: ev.append(('n',rnd.randint(0,m-2))); m-=2
    return ev
def isstring(ev,n):          # strand i goes from place i below to place i above, no closed components
    nx={}; cur=[('b',i) for i in range(n)]; k=0
    def join(a,b): nx.setdefault(a,[]).append(b); nx.setdefault(b,[]).append(a)
    for t,i in ev:
        if t=='u': k+=1; cur[i:i]=[('u',k,0),('u',k,1)]; join(('u',k,0),('u',k,1))
        elif t=='n': 
            if cur[i]==cur[i+1]: return False
            join(cur[i],cur[i+1]); del cur[i:i+2]
        else: cur[i],cur[i+1]=cur[i+1],cur[i]
    seen=set()
    for i in range(n): join(cur[i],('t',i)) 
    for i in range(n):
        p,q=None,('b',i)
        while True:
            seen.add(q); z=list(nx[q]); 
            if p in z: z.remove(p)
            if not z: break
            p,q=q,z[0]
        if q!=('t',i): return False
    return len(seen)==len(nx)
def close(ev,n): return [('u',i) for i in range(n)]+ev+[('n',i) for i in reversed(range(n))]
q=0
while q<N:
    n=rnd.choice([2,2,3]); ev=rand(n)
    if not isstring(ev,n) or len(ev)<5: continue
    q+=1
    C={'bar':[('nu+-'['un-+'.index(t)] if t in 'un' else fl[t],i) for t,i in reversed(ev)],'rot':[(fl[t] if t in 'un' else t,i) for t,i in reversed(ev)],'vert':[(fl[t] if t in '+-' else t,i) for t,i in ev]}
    for k,c in C.items(): print(k+str(q),*['%s %d'%e for e in close(ev+c,n)])
