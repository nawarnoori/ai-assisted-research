"""Own tools for the check of the additions to Paper B. Written from scratch.
A diagram is a list of events from bottom to top: ('cup',i), ('cap',i), ('x',i,e).
('x',i,+1) is the crossing sigma_i: the over strand goes from bottom left to top right.
Laurent polynomials are dictionaries exponent -> non-zero coefficient."""
def add(p,q,c=1,sh=0):
    r=dict(p)
    for e,a in q.items():
        v=r.get(e+sh,0)+c*a
        if v: r[e+sh]=v
        else: r.pop(e+sh,None)
    return r
def mul(p,q):
    r={}
    for e,a in p.items():
        for f,b in q.items():
            r[e+f]=r.get(e+f,0)+a*b
    return {e:a for e,a in r.items() if a}
def mirror(p): return {-e:a for e,a in p.items()}
def mod(p,m): return {e:a%m for e,a in p.items() if a%m}
DELTA={2:-1,-2:-1}
def join(m,i):
    """Put a cap on the points i,i+1 of the matching m. Returns (matching, loops)."""
    m=list(m); a,b=m[i],m[i+1]; loop=0
    if a==i+1: loop=1
    else: m[a]=b; m[b]=a
    n=[x-2 if x>i+1 else x for k,x in enumerate(m) if k not in(i,i+1)]
    return tuple(n),loop
def cup(m,i):
    n=[x+2 if x>=i else x for x in m]
    return tuple(n[:i]+[i+1,i]+n[i:])
def bracket(ev):
    st={():{0:1}}
    for x in ev:
        new={}
        i=x[1]-1
        for m,p in st.items():
            if x[0]=='cup': out=[(cup(m,i),p)]
            elif x[0]=='cap':
                n,l=join(m,i); out=[(n,mul(p,DELTA) if l else p)]
            else:
                n,l=join(m,i); q=mul(p,DELTA) if l else p
                out=[(m,{e+x[2]:a for e,a in p.items()}),(cup(n,i),{e-x[2]:a for e,a in q.items()})]
            for n,q in out: new[n]=add(new[n],q) if n in new else q
        st=new
    return st[()]           # the unknot has the value delta here
def divdelta(p):
    """Divide by -(A^2+A^-2)."""
    p=dict(p); r={}
    while p:
        e=max(p); a=p[e]; r[e-2]=-a
        p=add(p,DELTA,a,e-2)
    return r
def trace(ev):
    """components, writhe, colouring matrix"""
    pts=[]; links=[]; X=[]; n=0; par=[]
    def new():
        nonlocal n; par.append(n); n+=1; return n-1
    def find(a):
        while par[a]!=a: a=par[a]
        return a
    for x in ev:
        i=x[1]-1
        if x[0]=='cup':
            a,b=new(),new(); links.append((a,b,-1)); par[b]=a; pts[i:i]=[a,b]
        elif x[0]=='cap':
            a,b=pts[i],pts[i+1]; links.append((a,b,-1)); par[find(a)]=find(b); del pts[i:i+2]
        else:
            a,b=pts[i],pts[i+1]; c,d=new(),new()   # c top left, d top right
            links+=[(a,d,1),(b,c,1)]
            if x[2]>0: par[find(d)]=find(a); X.append((a,b,x[2],a,b,c))
            else: par[find(c)]=find(b); X.append((a,b,x[2],b,a,d))
            pts[i],pts[i+1]=c,d
    adj=[[] for _ in range(n)]
    for a,b,s in links: adj[a].append((b,s)); adj[b].append((a,s))
    dr=[0]*n; comp=0
    for s0 in range(n):
        if dr[s0]: continue
        comp+=1; dr[s0]=1; todo=[s0]
        while todo:
            a=todo.pop()
            for b,s in adj[a]:
                if dr[b]==0: dr[b]=dr[a]*s; todo.append(b)
                else: assert dr[b]==dr[a]*s
    w=sum(e*dr[a]*dr[b] for a,b,e,_,_,_ in X)
    roots=sorted({find(a) for a in range(n)}); ix={r:k for k,r in enumerate(roots)}
    M=[]
    for _,_,_,o,u,v in X:
        r=[0]*len(roots); r[ix[find(o)]]+=2; r[ix[find(u)]]-=1; r[ix[find(v)]]-=1; M.append(r)
    return comp,w,M
def det(M):
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for j in range(k+1,n):
                if M[j][k]: M[k],M[j]=M[j],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1] if n else 1
def jones(ev):
    c,w,_=trace(ev); assert c==1
    b=divdelta(bracket(ev))
    r={}
    for e,a in b.items():
        k=e-3*w; assert k%4==0; r[-k//4]=a*(-1)**(w%2)
    return r
def determinant(ev):
    """|Alexander polynomial at -1| from the colouring matrix; the Jones polynomial is not used."""
    c,w,M=trace(ev)
    if not M: return 1
    k=len(M[0]); assert k<=len(M) or k==1
    if k==1: return 1
    # drop one column; drop rows until square (any one relation follows from the others)
    N=[r[1:] for r in M]
    if len(N)>=k: N=N[:k-1]
    return abs(det(N))
def closed_braid(word,n):
    ev=[('cup',i) for i in range(1,n+1)]
    ev+=[('x',abs(g),1 if g>0 else -1) for g in word]
    return ev+[('cap',i) for i in range(n,0,-1)]
def inv(w): return [-g for g in reversed(w)]
a_=[1,-3]; b_=[2,1,-3,-2]
def ab(s):
    r=[]
    for c,k in s:
        g={'a':a_,'b':b_}[c]
        r+= g*k if k>0 else inv(g)*(-k)
    return r
U=[('a',-1),('b',2),('a',1),('b',2),('a',1),('b',3),('a',1),('b',3),('a',1),('b',1),('a',-1),('b',1),('a',-2)]
u=ab(U)
def free(w):
    r=[]
    for g in w:
        if r and r[-1]==-g: r.pop()
        else: r.append(g)
    return r
def betaS(S):
    w=[]
    for k in sorted(S): w+=[1 if k>0 else -1]*abs(k)+u+[-1 if k>0 else 1]*abs(k)
    return free(w)
def K(n,S,extra=()):
    """The diagram K(n,S) of the paper; the leftmost letter of a word is the top crossing."""
    ev=[('cup',1),('cup',2),('cup',2)]
    ev+=[('x',abs(g),1 if g>0 else -1) for g in reversed(betaS(S))]
    ev+=[('cap',1),('cup',3),('x',2,1),('x',2,1),('cap',1)]
    ev+=[('x',1,-1)]*n
    return ev+list(extra)+[('cap',2),('cap',1)]
def flip(ev): return [x if x[0]!='x' else ('x',x[1],-x[2]) for x in ev]
def consum(e1,e2):
    """Connected sum: put diagram e2, opened at its last cap, on the last cap of e1."""
    # e1 ends with ('cap',1) on two points; e2 starts with ('cup',1).
    assert e1[-1]==('cap',1) and e2[0]==('cup',1)
    return e1[:-1]+e2[1:]
TABLE=[('O',0,[],0),('3_1',1,[],0),('5_1',2,[2,3],0),('5_2',3,[],0),('8_21',4,[-5,-3,-2],1),
       ('9_43',5,[-2],0),('10_140',4,[0,1],0),('10_160',1,[-4,-3,-2],1)]
REF={'O':[0],'3_1':[1,3,4],'5_1':[2,4,5,6,7],'5_2':[1,2,4,5,6],'8_21':[3,4,7],'9_43':[0,1,7],
     '10_140':[0,1,2,3,5,6,7],'10_160':[0,2,3,5,6]}
F={8:1,7:-2,6:3,5:-4,4:4,3:-4,2:3,1:-2,0:1}
V31={4:-1,3:1,1:1}; V51={7:-1,6:1,5:-1,4:1,2:1}; V821={7:1,6:-2,5:2,4:-3,3:3,2:-2,1:2}
H=mul(mul({3:1,0:-1},{1:1,0:-1}),{2:1,0:1}); L={1:2,0:-1}
def fam(k,n):
    return add([{0:1},V31,V51,V821][k], H if k in(0,2) else mul(H,L), n)
def redF(p,m):
    """Remainder modulo (m, f), as a tuple of eight coefficients; negative exponents allowed."""
    r=[0]*8; fl=[F[i] for i in range(9)]
    pw={}
    def powr(e):
        v=[1]+[0]*7
        for _ in range(abs(e)):
            if e>0:
                c=v[7]; v=[((v[i-1] if i else 0)-c*fl[i])%m for i in range(8)]
            else:
                c=v[0]; v=[((v[i+1] if i<7 else 0)-c*fl[i+1])%m for i in range(8)]
        return v
    for e,a in p.items():
        v=powr(e); r=[(x+a*y)%m for x,y in zip(r,v)]
    return tuple(r)
def ev_quad(p,b,c):
    """Value of p at a root z of z^2 = b z + c (c = 1 or -1), as (x,y) meaning x + y z."""
    # inverse of z: z(z-b)=c, so z^-1 = c(z-b)
    x=y=0
    zi=(-c*b,c)
    def m(p,q): return (p[0]*q[0]+c*p[1]*q[1], p[0]*q[1]+p[1]*q[0]+b*p[1]*q[1])
    for e,a in p.items():
        v=(1,0)
        for _ in range(abs(e)): v=m(v,(0,1) if e>0 else zi)
        x+=a*v[0]; y+=a*v[1]
    return (x,y)
def conditions(p):
    """ABF conditions (1) to (5) over Z, exactly."""
    c=[sum(p.values())==1, sum(e*a for e,a in p.items())==0, ev_quad(p,-1,-1)==(1,0),
       ev_quad(p,0,-1) in((1,0),(-1,0))]
    x,y=ev_quad(p,1,-1)          # z = zeta_6; sqrt(-3) = 2z-1
    # x+yz = +-(sqrt -3)^m: m even: y=0, |x| a power of 3; m odd: value = r(2z-1), |r| a power of 3
    def pw(n):
        n=abs(n)
        if n==0: return False
        while n%3==0: n//=3
        return n==1
    c.append((y==0 and pw(x)) and True or (y%2==0 and x==-y//2 and pw(x)))
    if c[-1] and y==0:
        n=abs(x); k=0
        while n>1: n//=3; k+=1
    return c
