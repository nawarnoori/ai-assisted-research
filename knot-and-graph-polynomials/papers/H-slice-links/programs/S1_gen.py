"""Generates test links as closed braids. mode infect: 4..5-component links obtained from the unlink by infections
(two adjacent strands tied into a 0-framed knot J), conjugated by random braids; all Milnor invariants vanish.
mode comm: strand 4 (or 5) runs along an iterated commutator in the free group of the other strands."""
import random,sys
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
inv=lambda w:[-x for x in reversed(w)]
def comps(n,w):
    p=list(range(n))
    for l in w: i=abs(l)-1; p[i],p[i+1]=p[i+1],p[i]
    s=set();c=0
    for i in range(n):
        if i not in s:
            c+=1
            while i not in s: s.add(i); i=p[i]
    return c
def cable(word):   # 2-cable of a braid word: letter i -> strands 2i-1..2i+2
    r=[]
    for l in word:
        i=2*abs(l)-1; b=[i+1,i,i+2,i+1]
        r+= b if l>0 else inv(b)
    return r
mode=sys.argv[1]; N=int(sys.argv[2])
if mode=='infect':
    for q in range(N):
        mu=random.choice([3,4,4,4,5]); r=random.choice([1,2]) if mu<5 else 1
        # r infections; the extra pairs are mu+1.. ; for infection j bring the pair (mu-1,mu) next to its extra pair
        n=mu+2*r; w=[]
        for j in range(r):
            g=[random.choice([1,-1])*random.randint(1,mu-1) for _ in range(random.randint(0,6))]
            k=random.choice([3,-3])
            c=[(abs(l)+mu-2)*(1 if l>0 else -1) for l in cable([1]*k if k>0 else [-1]*(-k))]
            fr=[(mu-1)*(-1 if k>0 else 1)]*(2*abs(k))
            # move the j-th extra pair next to position mu-1,mu (past earlier extra pairs)
            sw=[]
            for z in range(j,0,-1):
                sw+= [l+mu+2*(z-1) for l in [2,1,3,2]]
            w+= g+sw+c+inv(sw)+fr+inv(g)
        print(f"infect{q}",n,comps(n,w),*w)
if mode=='comm':
    def A(i,n):  # strand n around strand i
        c=list(range(n-1,i,-1)); return c+[i,i]+inv(c)
    def com(x,y): return x+y+inv(x)+inv(y)
    n=int(sys.argv[4]) if len(sys.argv)>4 else 4
    X={i:A(i,n) for i in range(1,n)}
    a,b,c=X[1],X[2],X[3]
    fixed={'ab':com(a,b),'a_bc':com(a,com(b,c)),'ab_ac':com(com(a,b),com(a,c)),'a_bc_ab':com(a,com(com(b,c),com(a,b))),
     'a_ab_ac':com(a,com(com(a,b),com(a,c))),'b_bc_ab':com(b,com(com(b,c),com(a,b)))}
    for k,v in fixed.items(): print(k,n,comps(n,v),*v)
    def rnd(d):
        if d==0:
            i=random.randint(1,n-1); return X[i] if random.random()<.5 else inv(X[i])
        return com(rnd(random.randint(0,d-1)),rnd(random.randint(0,d-1)))
    for q in range(N):
        w=com(com(rnd(0),rnd(0)),com(rnd(0),rnd(0)))
        if random.random()<.7: w=com(rnd(0),w)
        if random.random()<.3: w=w+com(rnd(0),com(com(rnd(0),rnd(0)),com(rnd(0),rnd(0))))
        if w: print(f"r{q}",n,comps(n,w),*w)
if mode=='infectband':   # infect an unlink of m0 components, then add bands (fusions) down to mu components: infection of a ribbon link
    q=0
    while q<N:
        mu=random.choice([3,4,4,5]); b=random.choice([1,2]); m0=mu+b; r=1; n=m0+2; w=[]
        for j in range(2):
            pass
        g=[random.choice([1,-1])*random.randint(1,m0-1) for _ in range(random.randint(0,6))]
        k=random.choice([3,-3,5])
        c=[(abs(l)+m0-2)*(1 if l>0 else -1) for l in cable([1]*k if k>0 else [-1]*(-k))]
        w=g+c+[(m0-1)*(-1 if k>0 else 1)]*(2*abs(k))+inv(g)
        for _ in range(b):
            h=[random.choice([1,-1])*random.randint(1,m0-1) for _ in range(random.randint(2,9))]
            w=w+h+[random.choice([1,-1])*random.randint(1,m0-1)]+inv(h)
        if comps(n,w)!=mu: continue
        print(f"ib{q}",n,mu,*w); q+=1
