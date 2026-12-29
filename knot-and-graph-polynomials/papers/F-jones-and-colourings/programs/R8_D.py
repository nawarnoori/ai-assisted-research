# Theorem D: carries out the induction on K for random braids and checks chi (well defined, symmetric), H and c_j.
import random,sys,subprocess,collections
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); BIN=sys.argv[3]
M=3**19*5**6*7**5*11; CAPC={3:19,5:6,7:5}
def matmul(A,B,q): Bt=list(zip(*B)); return [[sum(x*y for x,y in zip(r,c))%q for c in Bt] for r in A]
def mv(A,y,q): return [sum(a*b for a,b in zip(r,y))%q for r in A]
def form(u,y): return sum(u[i]*y[i+1]-u[i+1]*y[i] for i in range(len(u)-1))   # <w_i,w_{i+1}> = 1
def T(v,m,q):
    g=len(v); return [[((i==j)-m*form(v,[int(k==j) for k in range(g)])*v[i])%q for j in range(g)] for i in range(g)]
def word_matrix(w,g,q):
    B=[[int(i==j) for j in range(g)] for i in range(g)]
    for i,m in w: B=matmul(B,T([int(k==i-1) for k in range(g)],m,q),q)
    return B
def solve(A,b,p):  # one solution of A z = b mod p, or None ; also kernel basis
    n=len(A);m=len(A[0]);R=[[x%p for x in r]+[c%p] for r,c in zip(A,b)];piv=[];k=0
    for c in range(m):
        i=next((i for i in range(k,n) if R[i][c]),None)
        if i is None: continue
        R[k],R[i]=R[i],R[k];iv=pow(R[k][c],-1,p);R[k]=[x*iv%p for x in R[k]]
        for i in range(n):
            if i!=k and R[i][c]: f=R[i][c];R[i]=[(x-f*y)%p for x,y in zip(R[i],R[k])]
        piv.append(c);k+=1
    z=None
    if not any(R[i][m] for i in range(k,n)):
        z=[0]*m
        for i,c in enumerate(piv): z[c]=R[i][m]
    ker=[]
    for c in range(m):
        if c in piv: continue
        y=[0]*m;y[c]=1
        for i,pc in enumerate(piv): y[pc]=-R[i][c]%p
        ker.append(y)
    return z,ker
def val(x,p,cap):
    if x==0: return cap
    k=0
    while x%p==0 and k<cap: x//=p;k+=1
    return k
def smith(A,p,cap):
    q=p**cap;A=[[x%q for x in r] for r in A];n=len(A);out=[]
    for k in range(n):
        v,i0,j0=min((val(A[i][j],p,cap),i,j) for i in range(k,n) for j in range(k,n))
        if v==cap: return out+[cap]*(n-k)
        out.append(v);A[k],A[i0]=A[i0],A[k]
        for r in A: r[k],r[j0]=r[j0],r[k]
        iu=pow(A[k][k]//p**v,-1,q)
        for i in range(k+1,n):
            f=A[i][k]//p**v*iu%q
            if f: A[i]=[(x-f*y)%q for x,y in zip(A[i],A[k])]
    return out
st=collections.Counter();bad=0;words=[]
for _ in range(N):
    p=random.choice([2,2,3,3,5,7]);K=random.randrange(2,9);n=random.choice([3,5,7,9]);g=n-1;q=p**(K+2)
    w=[]
    for _ in range(random.randrange(1,2*n)):
        h=[(random.randrange(1,n),random.choice([1,-1])) for _ in range(random.randrange(0,4))]
        w+=h+[(random.randrange(1,n),random.choice([1,-1,p,-p,p,-p,p*p]))]+[(i,-m) for i,m in reversed(h)]
    B0=word_matrix(w,g,q);Id=lambda B:[[(B[i][j]-(i==j))%q for j in range(g)] for i in range(g)]
    _,ker=solve(Id(B0),[0]*g,p);d=len(ker)
    if d==0: continue
    ys=[list(y) for y in ker];W=list(w);B=B0;ok=True
    for k in range(1,K):
        A=Id(B);im=[mv(A,y,q) for y in ys]
        if any(x%p**k for u in im for x in u): ok=False;break
        chi=[[form(ys[a],im[b])//p**k%p for b in range(d)] for a in range(d)]
        if any(form(ys[a],im[b])%p**k for a in range(d) for b in range(d)) or any(chi[a][b]!=chi[b][a] for a in range(d) for b in range(d)): ok=False;print('chi not symmetric');break
        # functionals dual to the basis ys mod p: rows F_a with F_a(y_b)=delta
        F=[solve([list(y) for y in ys],[int(a==b) for b in range(d)],p)[0] for a in range(d)]
        S=[[-sum(chi[a][b]*F[a][i]*F[b][j] for a in range(d) for b in range(d))%p for j in range(g)] for i in range(g)] # on the basis w_i
        # express S by mu_b=<v_{0,b},.>: values mu_b(w_i); S = sum C_ab mu_a mu_b, C = X^{-T} S X^{-1}
        X=[[form([1]*b+[0]*(g-b),[int(t==i) for t in range(g)])%p for i in range(g)] for b in range(1,g+1)]
        Xi=list(zip(*[solve(X,[int(a==b) for a in range(g)],p)[0] for b in range(g)]))   # inverse of X
        C=matmul(matmul([list(r) for r in zip(*Xi)],S,p),[list(r) for r in Xi],p)
        co={}
        for a in range(1,g+1):
            for b in range(a,g+1):
                c=C[a-1][b-1]
                if a==b: co[0,a]=co.get((0,a),0)+c
                else:
                    co[0,a]=co.get((0,a),0)+c;co[0,b]=co.get((0,b),0)+c;co[a,b]=co.get((a,b),0)-c
        for (a,b),c in co.items():
            c%=p
            if c>p//2: c-=p
            if c==0: continue
            G=[(i,-1) for i in range(a+1,b)];v=[int(a<t<=b) for t in range(1,g+1)]
            chk=v==[(x+1)%q-1 for x in mv(word_matrix(G,g,q),[int(t==b) for t in range(1,g+1)],q)]
            if not chk: ok=False;print('Lemma 7.4 wrong')
            W+=G+[(b,c*p**k)]+[(i,1) for i in range(b-1,a,-1)]
            B=matmul(B,T(v,c*p**k,q),q)
        A=Id(B);ny=[]
        for y in ys:
            u=mv(A,y,q);
            if any(x%p**k for x in u): ok=False;break
            z,_=solve(A,[x//p**k for x in u],p)
            if z is None: ok=False;print('no z');break
            ny.append([(s-p**k*t)%q for s,t in zip(y,z)])
        if not ok: break
        ys=ny
    e=smith(Id(B),p,K+2)
    if not ok or B!=word_matrix(W,g,q) or sum(x>=K for x in e)!=d or sum(x>0 for x in e)!=d or any((x-y)%p for r,s in zip(B,B0) for x,y in zip(r,s)):
        bad+=1;print('FAIL',p,K,n,w,e,d)
    st[f'p={p} K={K}']+=1;st['d>=4']+=d>=4;st['n=9']+=n==9
    if p>2 and K*(d+1)<=40 and len(W)<400 and len(words)<1500: words.append((p,K,d,n,W))
out=subprocess.run([BIN],input=''.join(f"x {n} "+' '.join(f'{i}:{m}' for i,m in W if m)+'\n' for p,K,d,n,W in words),capture_output=True,text=True,check=True).stdout.splitlines()
b2=0
for (p,K,d,n,W),l in zip(words,out):
    c=[int(x) for x in l.split('|')[1].split()]
    for j in range(0,d//2+1):
        x=c[j]%p**CAPC[p];vc=val(x,p,CAPC[p]);need=min(CAPC[p],K*(d-2*j)+(p==3 and j>0));st[f'c_j bound checked, p={p}']+=1
        if vc<need: b2+=1;print('FAIL c_j',p,K,d,j,vc)
        if vc==need<CAPC[p]: st[f'c_j bound attained, p={p}']+=1
print('failures of the construction',bad,'| failures of the bound for c_j',b2)
for k in sorted(st): print(' ',k,st[k])
