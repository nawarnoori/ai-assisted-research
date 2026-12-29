# Written from scratch for the referee report. Laurent polynomials are dicts exponent -> integer.
from collections import defaultdict
def add(p,q,c=1):
    r=dict(p)
    for k,v in q.items():
        r[k]=r.get(k,0)+c*v
        if r[k]==0: del r[k]
    return r
def mul(p,q):
    r=defaultdict(int)
    for a,x in p.items():
        for b,y in q.items(): r[a+b]+=x*y
    return {k:v for k,v in r.items() if v}
def red(p,m): return {k:v%m for k,v in p.items() if v%m} if m else p
# exponents of the braid u as in display (6): letters a, b with powers
A_=[1,-3]
def inv(w): return [-x for x in reversed(w)]
def power(w,k): return w*k if k>=0 else inv(w)*(-k)
def free(w):
    r=[]
    for x in w:
        if r and r[-1]==-x: r.pop()
        else: r.append(x)
    return r
def bpow(k): return [2]+power(A_,k)+[-2]
u=[]
for l,k in [('a',-1),('b',2),('a',1),('b',2),('a',1),('b',3),('a',1),('b',3),('a',1),('b',1),('a',-1),('b',1),('a',-2)]:
    u+= power(A_,k) if l=='a' else bpow(k)
def betaS(S):
    w=[]
    for k in sorted(S): w+=power([1],k)+u+power([1],-k)
    return w
# A diagram is a list of slices, read from BOTTOM to TOP: ('cup',i),('cap',i),('x',i,sign), i counted from 1.
def knot(n,beta):
    # closing arcs lie to the right: strands 1,2 of the tangle product and two arcs
    D=[('cup',1),('cup',2)]            # now places 1,2 are the tangle, 3,4 the arcs (2-3 inner, 1-4 outer)
    # Phi(beta): cup joining 2,3 below, beta, cap joining 1,2 above
    D+=[('cup',2)]+[('x',abs(x),1 if x>0 else -1) for x in reversed(beta)]+[('cap',1)]
    # clasp C: cup joining 3,4 below, sigma_2^2, cap joining 1,2 above
    D+=[('cup',3),('x',2,1),('x',2,1),('cap',1)]
    D+=[('x',1,-1)]*n
    D+=[('cap',2),('cap',1)]
    return D
def closure(m,w):
    D=[('cup',i) for i in range(1,m+1)]+[('x',abs(x),1 if x>0 else -1) for x in reversed(w)]
    return D+[('cap',i) for i in range(m,0,-1)]
def bracket(D,m=0):
    """Kauffman bracket by a transfer over crossingless matchings; <unknot>=1; coefficients mod m (0: integers)."""
    dl={2:-1,-2:-1}
    st={():{0:1}}      # matching: tuple partner index, polynomial; every closed loop gives dl, last one divided out
    def cup(M,i):
        M=[x if x<i else x+2 for x in M]; return tuple(M[:i]+[i+1,i]+M[i:])
    def cap(M,i):
        if M[i]==i+1: loop=1; M=list(M)
        else:
            loop=0; M=list(M); a,b=M[i],M[i+1]; M[a]=b; M[b]=a
        M=M[:i]+M[i+2:]
        return tuple(x if x<i else x-2 for x in M),loop
    for sl in D:
        new={}
        def put(M,p):
            q=red(add(new.get(M,{}),p),m)
            new[M]=q
        i=sl[1]-1
        for M,p in st.items():
            if sl[0]=='cup': put(cup(M,i),p)
            elif sl[0]=='cap':
                N,l=cap(M,i); put(N,mul(p,dl) if l else p)
            else:
                e=sl[2]; put(M,{k+e:v for k,v in p.items()})
                N,l=cap(M,i); p2=mul(p,dl) if l else p
                put(cup(N,i),{k-e:v for k,v in p2.items()})
        st=new
    p=dict(st[()]); q={}      # exact division by -(A^2+A^-2)
    while p:
        k=max(p); c=p[k]; q[k-2]=-c; p=red(add(p,{k:-c,k-4:-c}),m)
    return red(q,m)
def comps_writhe(D):
    """Follow the diagram as a curve: number of components and writhe, for every orientation of a knot the same."""
    edges=[];cur=[];nid=0;links=defaultdict(list);X=[]
    for sl in D:
        i=sl[1]-1
        if sl[0]=='cup':
            a,b=nid,nid+1; nid+=2; links[a].append((b,'b'));links[b].append((a,'b')); cur[i:i]=[a,b]
        elif sl[0]=='cap':
            a,b=cur[i],cur[i+1]; links[a].append((b,'t'));links[b].append((a,'t')); del cur[i:i+2]
        else:
            X.append((cur[i],cur[i+1],sl[2])); cur[i],cur[i+1]=cur[i+1],cur[i]
    # each vertical strand (id) has a bottom link and a top link
    direc={};c=0
    for s in range(nid):
        if s in direc: continue
        c+=1; x=s; up=1
        while x not in direc:
            direc[x]=up
            y=[z for z,e in links[x] if e==('t' if up>0 else 'b')][0]
            x=y; up=-up
    return c,sum(e*direc[a]*direc[b] for a,b,e in X)
def jones(D,m=0):
    c,w=comps_writhe(D)
    b=bracket(D,m); s=-1 if w%2 else 1
    v={k-3*w:s*x for k,x in b.items()}
    assert all(k%4==0 for k in v) or c%2==0
    return c,w,(red({-k//4:x for k,x in v.items()},m) if c%2 else {-k/4:x for k,x in v.items()})
REF={'O':[0],'31':[1,3,4],'51':[2,4,5,6,7],'52':[1,2,4,5,6],'821':[3,4,7],'943':[0,1,7],'10140':[0,1,2,3,5,6,7],'10160':[0,2,3,5,6]}
F=[0,2,6,8]
def modf(S):
    """exponent set of the residue mod f with exponents in 0..7"""
    S=set(S)
    while S and min(S)<0:
        k=min(S); S^={k+x for x in F}
    while S and max(S)>7:
        k=max(S); S^={k-8+x for x in F}
    return frozenset(S)
