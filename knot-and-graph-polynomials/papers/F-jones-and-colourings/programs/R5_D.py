# Generalised Proposition 7.3: with conjugates of sigma_i^(+-p^k) all d invariant factors divisible by p can be made divisible by p^K.
import random; random.seed(3)
def run(n,p,K,L):
    r=n-1; q=p**(K+1); J=[[(1 if b==a+1 else -1 if b==a-1 else 0) for b in range(r)] for a in range(r)]
    fm=lambda v,y: sum(v[a]*J[a][b]*y[b] for a in range(r) for b in range(r) if J[a][b])
    def T(v,k,y): c=k*fm(v,y); return [(y[i]-c*v[i])%q for i in range(r)]
    E=[[int(i==j) for j in range(r)] for i in range(r)]
    cols=[e[:] for e in E]; word=[(random.randrange(r),random.choice([1,-1,2,p,-p])) for _ in range(L)]
    for i,k in word: cols=[T(E[i],k,c) for c in cols]
    app=lambda y:[sum(cols[j][i]*y[j] for j in range(r))%q for i in range(r)]
    def B1(y): z=app(y); return [(z[i]-y[i])%q for i in range(r)]
    M=lambda:[[B1(E[j])[i]%p for j in range(r)] for i in range(r)]
    def solve(A,b):  # A x=b mod p, returns (x or None, kernel)
        A=[row[:]+[c%p] for row,c in zip(A,b)]; piv=[]; h=0
        for c in range(r):
            s=next((i for i in range(h,r) if A[i][c]%p),None)
            if s is None: continue
            A[h],A[s]=A[s],A[h]; iv=pow(A[h][c],-1,p); A[h]=[x*iv%p for x in A[h]]
            for i in range(r):
                if i!=h and A[i][c]: f=A[i][c]; A[i]=[(x-f*y)%p for x,y in zip(A[i],A[h])]
            piv.append(c); h+=1
        x=[0]*r; good=all(A[i][r]==0 for i in range(h,r))
        for i,c in enumerate(piv): x[c]=A[i][r]
        ker=[]
        for f in [c for c in range(r) if c not in piv]:
            k=[0]*r; k[f]=1
            for i,c in enumerate(piv): k[c]=-A[i][f]%p
            ker.append(k)
        return (x if good else None),ker
    M0=M(); ks=solve(M0,[0]*r)[1]; d=len(ks); ins=0
    for k in range(1,K):
        pk=p**k; Y=[[z//pk for z in B1(a)] for a in ks]; assert all(z%pk==0 for a in ks for z in B1(a))
        chi=[[fm(a,y)%p for y in Y] for a in ks]; assert all(chi[i][j]==chi[j][i] for i in range(d) for j in range(d))
        # a symmetric form S on W mod p with S(k_i,k_j)=-chi: extend k_i to a basis, write S in the basis mu_b of the dual, use squares
        mus=[[sum(E[t][i] for t in range(b)) for i in range(r)] for b in range(r+1)] # v_{0,b}
        # unknown symmetric matrix s_ab with sum s_ab mu_a(k_i)mu_b(k_j) = -chi : solved through dual vectors of the k_i
        P=[[fm(mus[b],a)%p for b in range(1,r+1)] for a in ks]
        dual=[]
        for i in range(d):
            A=[P[t][:] if t<d else [0]*r for t in range(r)]; dual.append(solve(A,[int(t==i) for t in range(r)])[0])
        S=[[(-sum(chi[i][j]*dual[i][a]*dual[j][b] for i in range(d) for j in range(d)))%p for b in range(r)] for a in range(r)]
        moves=[]
        for a in range(r):
            moves.append((mus[a+1],S[a][a]+sum(S[a][b] for b in range(r) if b!=a)))
            for b in range(a+1,r): moves.append(([(y-x) for x,y in zip(mus[a+1],mus[b+1])],-S[a][b]))
        for v,e in moves:
            if e%p: cols=[None if False else c for c in cols]; new=[app(T(v,pk*(e%p),E[j])) for j in range(r)]; cols=new; ins+=1
        ks2=[]
        for a in ks:
            y=[z//pk for z in B1(a)]; assert all(z%pk==0 for z in B1(a)); z,_=solve(M(),y); assert z is not None
            ks2.append([(a[i]-pk*z[i])%q for i in range(r)])
        ks=ks2
    assert M()==M0
    assert all(z%p**K==0 for a in ks for z in B1(a)); return d
from collections import Counter
for p in (2,3,5,7):
    for K in (2,3,5,6): print("p",p,"K",K,"number of braids by d:",sorted(Counter(run(random.choice([3,5,7,9]),p,K,random.randrange(1,14)) for _ in range(250)).items()),"all d factors made divisible by p^K, and the matrix modulo p unchanged")
