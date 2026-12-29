# Separate tests of A.2/A.3 (formula (A.1), for p = 3, 5, 7), A.4 (bases agree modulo p), A.5 (alternating tensor), A.6 (top coefficient).
import random,sys,subprocess,collections
from itertools import combinations,permutations
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); BIN=sys.argv[3]
def val(x,p,cap):
    if x==0: return cap
    k=0
    while x%p==0 and k<cap: x//=p;k+=1
    return k
def letter(n,i,e): # b^0(sigma_i^e): y -> y - e<w_i,y>w_i , <w_i,y> = y_{i+1}-y_i
    A=[[int(a==b) for b in range(n)] for a in range(n)]
    for a in (i-1,i): A[a][i-1]+=e;A[a][i]-=e
    return A
def mm(A,B,q): Bt=list(zip(*B));return [[sum(x*y for x,y in zip(r,c))%q for c in Bt] for r in A]
def mv(A,y,q): return [sum(a*b for a,b in zip(r,y))%q for r in A]
def reg(v): # region coordinates of v in W
    a=[];s=0
    for x in v[:-1]: s=x-s;a.append(s)
    return a
def fo(v,y): return sum(a*(y[k+1]-y[k]) for k,a in enumerate(reg(v)))
def smithUV(A,q,p,cap):
    n=len(A);A=[r[:] for r in A];U=[[int(i==j) for j in range(n)] for i in range(n)];V=[r[:] for r in U];det=1;g=[]
    for k in range(n):
        v,i0,j0=min((val(A[i][j],p,cap),i,j) for i in range(k,n) for j in range(k,n))
        if i0!=k: A[k],A[i0]=A[i0],A[k];U[k],U[i0]=U[i0],U[k];det=-det
        if j0!=k:
            for R in (A,V):
                for r in R: r[k],r[j0]=r[j0],r[k]
            det=-det
        g.append(A[k][k])
        if v==cap: continue
        iu=pow(A[k][k]//p**v,-1,q)
        for i in range(k+1,n):
            f=A[i][k]//p**v*iu%q
            A[i]=[(x-f*y)%q for x,y in zip(A[i],A[k])];U[i]=[(x-f*y)%q for x,y in zip(U[i],U[k])]
        for j in range(k+1,n):
            f=A[k][j]//p**v*iu%q
            for R in (A,V):
                for r in R: r[j]=(r[j]-f*r[k])%q
    return U,V,g,det
def kernel(A,p):
    m=len(A[0]);R=[[x%p for x in r] for r in A];piv=[];k=0
    for c in range(m):
        i=next((i for i in range(k,len(R)) if R[i][c]),None)
        if i is None: continue
        R[k],R[i]=R[i],R[k];iv=pow(R[k][c],-1,p);R[k]=[x*iv%p for x in R[k]]
        for i in range(len(R)):
            if i!=k and R[i][c]: f=R[i][c];R[i]=[(x-f*y)%p for x,y in zip(R[i],R[k])]
        piv.append(c);k+=1
    out=[]
    for c in range(m):
        if c not in piv:
            y=[0]*m;y[c]=1
            for i,pc in enumerate(piv): y[pc]=-R[i][c]%p
            out.append(y)
    return out,piv
def inverse(A,q,p):
    n=len(A);R=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
    for c in range(n):
        i=next(i for i in range(c,n) if R[i][c]%p);R[c],R[i]=R[i],R[c];iv=pow(R[c][c],-1,q);R[c]=[x*iv%q for x in R[c]]
        for i in range(n):
            if i!=c: f=R[i][c];R[i]=[(x-f*y)%q for x,y in zip(R[i],R[c])]
    return [r[n:] for r in R]
class Q:   # values of Q_beta through (27); forms are row vectors, vectors are columns
    def __init__(s,n,w,q): s.n,s.w,s.q=n,w,q
    def table(s,ks,ys):
        q=s.q;ks=[k[:] for k in ks];ys=[y[:] for y in ys];R={}
        P=list(combinations(range(len(ks)),2));P2=list(combinations(range(len(ys)),2))
        for i,e in s.w:
            if e>0: pass
            L=letter(s.n,i,e);Li=letter(s.n,i,-e)
            kk,yy=ks,ys
            for a,b in P:
                x=(kk[a][i-1]*kk[b][i]-kk[a][i]*kk[b][i-1])%q
                if x:
                    for c,d in P2: R[a,b,c,d]=(R.get((a,b,c,d),0)+e*x*(yy[c][i-1]*yy[d][i]-yy[c][i]*yy[d][i-1]))%q
            ks=[[sum(k[t]*L[t][c] for t in range(s.n))%q for c in range(s.n)] for k in ks];ys=[mv(Li,y,q) for y in ys]
        return R
def matchings(S):
    if not S: yield [],1;return
    a=S[0]
    for t in range(1,len(S)):
        for m,s in matchings(S[1:t]+S[t+1:]): yield [(a,S[t])]+m,s*(-1)**(t-1)
def psign(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def divpow(R,I,j,q): # top coefficient of Q^{[j]} on the arguments I
    ML=list(matchings(list(I)));tot=0
    for ml,sl in ML:
        for mr,sr in ML:
            for pr in permutations(range(j)):
                x=sl*sr
                for a in range(j):
                    x=x*R.get(ml[a]+mr[pr[a]],0)%q
                    if not x: break
                tot+=x
    return tot%q
M=3**19*5**6*7**5*11;st=collections.Counter();bad=0;jobs=[]
while len(jobs)<N:
    p=random.choice([3,3,5,7]);n=random.choice([5,5,7]);w=[]
    for _ in range(random.randrange(n-1,2*n)):
        g=[(random.randrange(1,n),random.choice([1,-1])) for _ in range(random.randrange(0,5))]
        w+=g+[(random.randrange(1,n),random.choice([1,-1]))]*(p*random.choice([1,1,1,2,p if p==3 else 1]))+[(i,-e) for i,e in reversed(g)]
    for _ in range(random.randrange(1,4)):
        g=[(random.randrange(1,n),random.choice([1,-1])) for _ in range(random.randrange(0,6))]
        k=random.choice([3,3,5]);t=random.randrange(1,n-k+2)
        w=w+g+[(i,1) for i in range(t,t+k-1)]*(2*k)+[(i,-e) for i,e in reversed(g)]
    for _ in range(random.randrange(0,2)): w.append((random.randrange(1,n),1))
    if len(w)<420: jobs.append((p,n,w))
out=subprocess.run([BIN],input=''.join(f"x {n} "+' '.join(f'{i}:{e}' for i,e in w)+'\n' for p,n,w in jobs),capture_output=True,text=True,check=True).stdout.splitlines()
for (p,n,w),l in zip(jobs,out):
    c=[int(x) for x in l.split('|')[1].split()];cap=5;q=p**cap
    B=[[int(a==b) for b in range(n)] for a in range(n)]
    for i,e in w: B=mm(B,letter(n,i,e),q)
    Nm=[[((a==b)-B[a][b])%q for b in range(1,n)] for a in range(1,n)];r=n-1
    U,V,g,det=smithUV(Nm,q,p,cap);ex=[val(x,p,cap) for x in g];d=sum(x>0 for x in ex)
    if ex!=sorted(ex): print('order',ex);continue
    kap=[[0]+u for u in U];ys=[[0]+[V[t][i] for t in range(r)] for i in range(r)]
    for j in range(1,min(d//2,3)+1):
        E=ex[:r-2*j];P=sum(E)
        if P+1>min(cap,{3:19,5:6,7:5}[p]) or (j==3 and st[f'(A.1) p={p} j=3']>40): continue
        R=Q(n,w,q).table(kap,[mv(B,y,q) for y in ys]);tot=0
        for I in combinations(range(r),2*j):
            G=1
            for t in range(r):
                if t not in I: G=G*g[t]%q
            if G: tot+=G*divpow(R,I,j,q)
        md=p**(P+1);x=tot*pow(det%q,-1,q)%md
        st[f'(A.1) p={p} j={j}']+=1;st[f'(A.1) p={p} j={j}, value not 0']+=(x!=0);st[f'(A.1) P divisible by p, p={p}']+=P>0
        if (c[j]-x)%md: bad+=1;print('FAIL A.1',p,n,j,ex,c[j]%md,x)
    # A.4 on W = span of w_i, basis w_1..w_{r}
    Bw=[[0]*r for _ in range(r)]
    for t in range(r):
        im=reg(mv(B,[int(a in (t,t+1)) for a in range(n)],q))
        for a in range(r): Bw[a][t]=im[a]%q
    J=[[(b==a+1)-(b==a-1) for b in range(r)] for a in range(r)];A1=[[(Bw[a][b]-(a==b))%q for b in range(r)] for a in range(r)];Em=mm(J,A1,q)
    ker,piv=kernel(A1,p)
    if len(ker)!=d: bad+=1;print('FAIL dim')
    if d>=2:
        Y=[[int(t==c_) for t in range(r)] for c_ in piv]   # the pivot coordinates give a complement of the kernel
        EE=lambda X,Z: mm(mm(X,Em,q),[list(z) for z in zip(*Z)],q)
        if Y:
            Mi=inverse(EE(Y,Y),q,p);c1=mm(Mi,EE(Y,ker),q);c2=mm(EE(ker,Y),Mi,q)
            rho=[[(k[t]-sum(c1[a][s]*Y[a][t] for a in range(len(Y))))%q for t in range(r)] for s,k in enumerate(ker)]
            lam=[[(k[t]-sum(c2[s][a]*Y[a][t] for a in range(len(Y))))%q for t in range(r)] for s,k in enumerate(ker)]
        else: rho=lam=ker
        G=EE(lam,rho);bas=lam+Y;Bi=inverse(bas,q,p);q1=q//p
        im=[mv(A1,z,q) for z in rho];S=[[x//p for x in row[:d]] for row in mm(im,Bi,q)]
        h2=pow(2,-1,q);X=[[((a==b)+p*h2*S[a][b])%q for b in range(d)] for a in range(d)];XG=mm(X,G,q)
        ok=all((G[b][a]-G[a][b]-p*sum(S[a][u]*G[u][b] for u in range(d)))%q==0 for a in range(d) for b in range(d))
        ok&=all((XG[a][b]-XG[b][a])%q==0 for a in range(d) for b in range(d)) and all((x-y)%p==0 for a,b in zip(lam,rho) for x,y in zip(a,b))
        ok&=not any(x%p for row in G for x in row) and [val(x,p,cap) for x in smithUV(G,q,p,cap)[2]]==ex[r-d:]
        st['A.4 links']+=1
        if not ok: bad+=1;print('FAIL A.4',p,n,ex)
    if p==3 and d>=2:   # A.5
        kv=[[(k[t-1] if t else 0)+(k[t] if t<r else 0) for t in range(n)] for k in ker]
        forms=[[ (([0]+k+[0])[t]-([0]+k+[0])[t+1])%3 for t in range(n)] for k in ker]   # <v,e_k> = a_{k-1}-a_k
        R=Q(n,w,3).table(forms,kv)
        def val4(a,b,c_,d_):
            if a==b or c_==d_: return 0
            s=1
            if a>b: a,b,s=b,a,-s
            if c_>d_: c_,d_,s=d_,c_,-s
            return s*R.get((a,b,c_,d_),0)%3
        st[f'A.5 d={d}']+=1;nz=0
        for a in range(d):
            for b in range(d):
                for c_ in range(d):
                    for d_ in range(d):
                        x=val4(a,b,c_,d_);nz|=x
                        if (x+val4(a,c_,b,d_))%3: bad+=1;print('FAIL A.5')
        st['A.5 tensor not 0']+=bool(nz)
for j,cnt in ((2,81),(3,300),(4,6)):
    for _ in range(cnt):
        om={I:random.randrange(-4,5) for I in combinations(range(2*j),4)}
        R={}
        for I in combinations(range(2*j),2):
            for Jj in combinations(range(2*j),2):
                if not set(I)&set(Jj): t=I+Jj;R[t]=psign(t)*om[tuple(sorted(t))]
        x=divpow(R,range(2*j),j,9);st[f'A.6 j={j}']+=1;st[f'A.6 j={j}, not 0 modulo 9']+=(x!=0)
        if x%3: bad+=1;print('FAIL A.6',j)
print('failures',bad)
for k in sorted(st): print(' ',k,st[k])
