"""Own check of Lemma 4 (part A), of Proposition 5 on new random braids (part B) and of the ring value (part C).
Part A works over Z[x]/x^3 with 32x32 matrices built from the action (haction) of Paper E, and reads off the
normal-ordered coefficients by Moebius inversion. Part B compares with X2_words (Temperley-Lieb, another method)."""
import random,subprocess,os,sys
from math import factorial
HERE=os.path.dirname(os.path.abspath(__file__))
# ---------- Grassmann algebra: generators 0..m-1 = basis vectors E, m..2m-1 = contractions I, all anticommuting
def gmul(A,B,mod=None):
    R={}
    for a,x in A.items():
        for b,y in B.items():
            if a&b: continue
            s=0;t=a>>1
            while t: s+=bin(t&b).count('1'); t>>=1
            v=R.get(a|b,0)+(-x*y if s&1 else x*y)
            R[a|b]=v
    return {k:v for k,v in R.items() if (v%mod if mod else v)}
def gadd(*L):
    R={}
    for c,A in L:
        for k,v in A.items(): R[k]=R.get(k,0)+c*v
    return {k:v for k,v in R.items() if v}
def lin(vec,off): return {1<<(i+off):c for i,c in enumerate(vec) if c}
def theta(frame,forms,m):       # frame a1,b1,a2,b2 ; forms a1*,b1*,a2*,b2* ; Theta=2(h^2+4ef)
    h={};e={};f={}
    for i in range(0,len(frame),2):
        a,b=lin(frame[i],0),lin(frame[i+1],0); A,B=lin(forms[i],m),lin(forms[i+1],m)
        h=gadd((1,h),(1,gmul(a,A)),(1,gmul(b,B))); e=gadd((1,e),(1,gmul(a,b))); f=gadd((1,f),(1,gmul(B,A)))
    return gadd((2,gmul(h,h)),(8,gmul(e,f)))
def walt(y):                    # coordinates in the basis w_i after removing f_0
    n=len(y); al=sum((-1)**i*y[i] for i in range(n)); y=[v-al for v in y]; c=[];p=0
    for k in range(n-1): p=y[k]-p; c.append(p)
    assert p==y[-1]; return c
def form(x,y):
    s,t=walt(x),walt(y); return sum(s[i]*t[i+1]-s[i+1]*t[i] for i in range(len(s)-1))
def dual(frame,n):              # a*(y)=<y,b>, b*(y)=<a,y>
    I=[[int(i==k) for i in range(n)] for k in range(n)]; F=[]
    for i in range(0,len(frame),2):
        a,b=frame[i],frame[i+1]; F+=[[form(y,b) for y in I],[form(a,y) for y in I]]
    return F
W5=[[1,1,0,0,0],[0,1,1,0,0],[1,1,1,1,0],[0,0,0,1,1]]
# ---------- part A
n=5;N=32
def padd(p,q,s=1): return tuple(a+s*b for a,b in zip(p,q))
def pmul(p,q): return (p[0]*q[0],p[0]*q[1]+p[1]*q[0],p[0]*q[2]+p[1]*q[1]+p[2]*q[0])
one=(1,0,0);T=(-1,1,0)
def S(i,M):                     # rows of M are basis states; multiply by 1-h_i on the left
    M=[r[:] for r in M]; p,q=1<<i,1<<(i+1)
    for m in range(N):
        if m&p and not m&q:
            k=m^p^q; A,B=M[m],M[k]      # h: e_i->t(e_i+e_{i+1}), e_{i+1}->e_i+e_{i+1}
            H=[padd(pmul(T,u),v) for u,v in zip(A,B)]
            M[m]=[padd(u,v,-1) for u,v in zip(A,H)]; M[k]=[padd(u,v,-1) for u,v in zip(B,H)]
    return M
M=[[one if i==j else (0,0,0) for j in range(N)] for i in range(N)]
for _ in range(10):
    for i in range(4): M=S(i,M)
bits=lambda m:[i for i in range(n) if m>>i&1]
def action(P,Q,A):              # e_P * iota(q_r)...iota(q_1) on the product A (q ascending applied first): sign and result
    s=1;B=bits(A)
    for q in bits(Q):
        if q not in B: return 0,0
        k=B.index(q); s*=(-1)**k; B.pop(k)
    if any(p in B for p in bits(P)): return 0,0
    C=bits(P)+B; inv=sum(C[i]>C[j] for i in range(len(C)) for j in range(i+1,len(C)))
    return s*(-1)**inv,sum(1<<i for i in C)
coef={}
for size in range(n+1):         # Moebius: the coefficient of e_P iota_Q from the column A=Q
    for Q in range(N):
        if len(bits(Q))!=size: continue
        col=[M[r][Q] for r in range(N)]
        for q in range(N):
            if q&Q==q and q!=Q:
                for P in range(N):
                    c=coef.get((P,q))
                    if c:
                        s,r=action(P,q,Q)
                        if s: col[r]=padd(col[r],c,-s)
        for P in range(N):
            if any(col[P]):
                s,r=action(P,Q,Q); assert r==P; coef[P,Q]=tuple(s*c for c in col[P])
def rev(Q,m):                   # iota(q_r)..iota(q_1) as Grassmann monomial: sign to ascending order
    k=len(bits(Q)); return (-1)**(k*(k-1)//2)
def part(x,k):
    return {P|(Q<<n):c[x]*rev(Q,n) for (P,Q),c in coef.items() if c[x] and len(bits(Q))==k}
maxp=[max([len(bits(Q)) for (P,Q),c in coef.items() if c[x]]) for x in range(3)]
Th=theta(W5,dual(W5,5),5); Th2=gmul(Th,Th)
print("A: colours fixed; largest number of pairs at x^0,x^1,x^2:",maxp)
print("A: part with 2 pairs at x^1 equals Theta:",part(1,2)==Th,"; part with 4 pairs at x^2 equals Theta^2/2:",gadd((2,part(2,4)))==Th2,"; Theta^3=0:",gmul(Th2,Th)=={},"; x^0 is the identity:",{k:c[0] for k,c in coef.items() if c[0]}=={(0,0):1})
# ---------- part B
def act(g,y):
    i=abs(g)-1;y=list(y);a,b=y[i],y[i+1]; y[i],y[i+1]=(2*a-b,a) if g>0 else (b,2*b-a); return y
def minorframe(F,n):            # to coordinates in w-basis (vectors) and values on w-basis (forms)
    ws=[[int(k in(i,i+1)) for k in range(n)] for i in range(n-1)]
    return [walt(v) for v in F],[[sum(a*b for a,b in zip(f,w)) for w in ws] for f in dual(F,n)]
def top(blocks,n,mod):          # top coefficient of prod(1+eps Theta+Theta^2/2)
    m=n-1; tot={0:1}
    for eps,F in blocks:
        V,D=minorframe(F,n); t=theta(V,D,m); t2=gmul(t,t); assert all(v%2==0 for v in t2.values())
        E=gadd((1,{0:1}),(eps,t),(1,{k:v//2 for k,v in t2.items()}))
        tot={k:v%mod for k,v in gmul(tot,E,mod).items()}
    k=m; s=(-1)**(k*(k-1)//2)
    return s*tot.get((1<<2*m)-1,0)%mod
def partB(seed,tests):
    rnd=random.Random(seed); lines=[];exp=[];mod=3**20
    for n,nb,cl in tests:
        blocks=[];word=[]
        for _ in range(nb):
            l=rnd.randrange(n-4); g=[rnd.choice((1,-1))*rnd.randrange(1,n) for _ in range(cl)]; eps=rnd.choice((1,-1))
            F=[[0]*l+v+[0]*(n-5-l) for v in W5]
            for x in g: F=[act(x,v) for v in F]
            c=[l+i for _ in range(10) for i in (1,2,3,4)]
            word+=[-x for x in reversed(g)]+(c if eps>0 else [-x for x in reversed(c)])+g; blocks.append((eps,F))
        lines.append("%d %d %s"%(n,len(word)," ".join(map(str,word)))); exp.append((n,top(blocks,n,mod)))
    out=subprocess.run([HERE+"/X2_words","6","3","20"],input="\n".join(lines)+"\n",capture_output=True,text=True).stdout.split("\n")
    cs=[list(map(int,l.split(":")[1].split())) for l in out if "c mod" in l]; ds=[int(l.split("d_3=")[1].split()[0]) for l in out if "d_3=" in l]
    ok=nz=low=dd=0; vals={}
    for (n,e),c,d in zip(exp,cs,ds):
        j=(n-1)//2; ok+= c[j] in (e,-e%mod); nz+= e!=0; low+= all(v==0 for v in c[:j]); dd+= d==2*j
        v=99 if e==0 else next(k for k in range(99) if e%3**(k+1)); vals[n,v]=vals.get((n,v),0)+1
    print("B: braids %d; c_j equals the predicted top coefficient up to sign modulo 3^20: %d; not zero: %d; c_0..c_(j-1)=0: %d; d_3=2j: %d"%(len(exp),ok,nz,low,dd)); print("   number of braids by (strands, v_3(c_j)):",dict(sorted(vals.items())))
if len(sys.argv)>1:
    partB(int(sys.argv[1]),[(5,2,6)]*20+[(7,3,8)]*40+[(7,4,12)]*40+[(7,6,20)]*20+[(9,4,10)]*6)
