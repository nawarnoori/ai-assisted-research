"""Theorems A, A', B as stated, and a signed version of B (not in the paper)."""
from R3_core import *
import sys,time
def det(M):
    n=len(M);A=[[Fr(x) for x in r] for r in M];d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]),None)
        if p is None:return Fr(0)
        if p!=i:A[i],A[p]=A[p],A[i];d=-d
        d*=A[i][i]
        for r in range(i+1,n):
            f=A[r][i]/A[i][i]
            if f:A[r]=[a-f*c for a,c in zip(A[r],A[i])]
    return d
def dot(a,c):return sum(x*z for x,z in zip(a,c))
def Klattice_bases(B):
    """common basis k_i of K on both sides: kappa_i pr=<k_i,.>-<k_i,e1>alt, y_i=k_i-(k_i)_1 f0; returns kap,y,D_K"""
    n=B.n;ks=B.K();kap=[]
    for k in ks:
        r=form(k);kap.append([x-r[0]*(-1)**i for i,x in enumerate(r)])
    y=[[c-k[0] for c in k] for k in ks]
    assert y==B.y
    nu=B.nu
    if nu==0:return kap,y,B.D
    for cols in combinations(range(n),nu):
        a=det([[r[c] for c in cols] for r in B.kap])
        if a:
            q=det([[r[c] for c in cols] for r in kap])/a;assert abs(q)==1
            # both sets are bases of the same lattice
            return kap,y,int(B.D*q)
def top_even(B,kap,y):
    nu=B.nu
    X=curv_elem(lambda i,j,k,l:B.Q(kap[i],kap[j],y[k],y[l]),nu)
    return expo_top(X,nu)
def pair(f,p,kap,y):
    a=[dot(k,f)%P for k in kap];c=[dot(p,z)%P for z in y]
    return a,c
def top_odd(B,kap,y):
    """Top(Q^{j-1}/(j-1)! A + Q^{j-2}/(j-2)! T) mod P, with G,U,V of B"""
    n=B.n;nu=B.nu;j=(nu+1)//2;m=n-1;r=len(B.d)
    G=[[sum(B.V[a][k]*pow(B.d[k],-1,P)*B.U[k][c] for k in range(r))%P for c in range(m)] for a in range(m)]
    # g(f,psi)=psi(B i G pr f)
    BG=[[sum(B.B[a][k+1]*G[k][c] for k in range(m))%P for c in range(m)] for a in range(n)]
    def gr(f):return [sum(BG[a][c]*f[c+1] for c in range(m))%P for a in range(n)]
    L=[]
    A={}
    def add(f,p,co):
        a,c=pair(f,p,kap,y)
        for i in range(nu):
            for k in range(nu):
                v=a[i]*c[k]%P*co%P
                if v:A[(1<<i,1<<k)]=(A.get((1<<i,1<<k),0)+v)%P
    for k in range(n):
        e=[int(i==k) for i in range(n)];add(e,e,-1)
    for e,f1,f2,p1,p2 in B.let:
        s=[a+c for a,c in zip(f1,f2)]
        if e>0:add(s,p2,-1)
        else:add(s,p1,1)
        g1,g2=gr(f1),gr(f2)
        add(f1,p2,e*dot(p1,g2));add(f2,p1,e*dot(p2,g1));add(f2,p2,-e*dot(p1,g1));add(f1,p1,-e*dot(p2,g2))
        L.append((e,(f1,f2),(p1,p2),(g1,g2),[[dot(k,f)%P for k in kap] for f in (f1,f2)],[[dot(p,z)%P for z in y] for p in (p1,p2)]))
    Tt={}
    if nu>=3:
        tr=list(combinations(range(nu),3))
        def d3(a,b_,c):
            return [(a[i]*(b_[j]*c[k]-b_[k]*c[j])-a[j]*(b_[i]*c[k]-b_[k]*c[i])+a[k]*(b_[i]*c[j]-b_[j]*c[i]))%P for i,j,k in tr]
        for m1,(e1,f,p,g_,F,S) in enumerate(L):
            for m2,(e2,f_,p_,g2,F2,S2) in enumerate(L):
                for a in (0,1):
                    for c in (0,1):
                        ga=dot(p[a],g2[c])+(dot(p[a],f_[c]) if m1<m2 else 0)
                        ga=ga*e1*e2%P
                        if not ga:continue
                        u=d3(F[a],F[1-a],F2[1-c]);v=d3(S2[c],S[1-a],S2[1-c])
                        for i,x in enumerate(u):
                            if x:
                                for k,z in enumerate(v):
                                    if z:
                                        ky=(i,k);Tt[ky]=(Tt.get(ky,0)+ga*x%P*z)%P
        Tt={(sum(1<<q for q in tr[i]),sum(1<<q for q in tr[k])):v for (i,k),v in Tt.items()}
    X=curv_elem(lambda i,k,l,q:B.Q(kap[i],kap[k],y[l],y[q])%P,nu)
    def pw(t):
        Z={(0,0):1}
        for i in range(1,t+1):
            Z={k:v*pow(i,-1,P)%P for k,v in emul(Z,X).items()}
        return Z
    t=topcoef(emul(pw(j-1),A),nu)
    tT=topcoef(emul(pw(j-2),Tt),nu)%P if j>=2 else 0
    return (t+tT)%P,tT
def limit(n,w,j):
    """V/(t+1)^j at s=i as (integer, power of i): value = c * i^k"""
    c=coeffs(n,w,j);u=sum(1 if g>0 else -1 for g in w)-n+1
    return c,(-u)%4      # (-i)^u=i^(-u)
def check(n,w,st):
    B=Braid(n,w);nu=B.nu
    if nu==0:return
    J=(nu+1)//2
    c=coeffs(n,w,J);u=sum(1 if g>0 else -1 for g in w)-n+1
    ok=all(x==0 for x in c[:J]);r=st.setdefault(nu,[0]*6);r[0]+=1
    if c[J]:r[1]+=1
    sg,rk=signature(seifert_sym(n,w))
    if nu%2==0:
        ok&=(c[J]==B.D*top_even(B,B.kap,B.y))
        if n%2:
            kap,y,DK=Klattice_bases(B);t=top_even(B,kap,y)
            ok&=(c[J]==DK*t)
            r[3]+=1
            # A': (-i)^u c_j=(-1)^j i^sigma |Tors| Top_K
            v=B.tors*t*(-1)**J
            e=(sg+u)%4
            ok&=(e%2==0 or v==0) and (c[J]==(v if e%4==0 else -v))
    else:
        t,tT=top_odd(B,B.kap,B.y);ok&=((c[J]+B.D*t)%P==0)
        if tT:r[2]+=1
        if n%2:
            kap,y,DK=Klattice_bases(B);t,_=top_odd(B,kap,y);r[3]+=1
            # signed B: (-i)^u c_j=(-1)^(j+1) i^(sigma+1)|Tors|Top_K(...)
            v=B.tors*t*(-1)**(J+1)%P;e=(sg+1+u)%4
            good=((e%2==0 or v==0) and (c[J]-(v if e%4==0 else -v))%P==0)
            r[4]+=not good
    if not ok:r[5]+=1;print("FAIL",n,w,nu,flush=True)
def sample(rng):
    k=rng.random();n=rng.randrange(3,8)
    if k<.3:w=rnd(n,rng.randrange(2,14),rng)
    elif k<.6: # products of conjugated squares: pure braids
        w=[]
        for _ in range(rng.randrange(2,6)):
            g=rnd(n,rng.randrange(0,4),rng);i=rng.randrange(1,n);w+=g+[rng.choice([-1,1])*i]*2+inv(g)
    elif k<.85 and n>=5: # commutators of pure braids times small words
        a=rnd(n,rng.randrange(1,3),rng);a=a+[a[-1]]+inv(a[:-1])
        g=rnd(n,rng.randrange(0,3),rng);b_=g+[rng.randrange(1,n)]*2+inv(g)
        w=a+b_+inv(a)+inv(b_)+(rnd(n,rng.randrange(0,3),rng) if rng.random()<.5 else [])
    else: # conjugates of the square of the full twist on three strands
        w=[]
        for _ in range(rng.randrange(1,3)):
            g=rnd(n,rng.randrange(0,4),rng);i=rng.randrange(1,n-1);z=[i,i+1]*6
            w+=g+(z if rng.random()<.5 else inv(z))+inv(g)
        w+=rnd(n,rng.randrange(0,3),rng)
    return n,w
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time();st={}
    quota=int(sys.argv[3])
    while time.time()-t0<T:
        n,w=sample(rng)
        if not w or len(w)>60:continue
        nu=Braid(n,w).nu
        if nu==0 or st.get(nu,[0])[0]>=quota:continue
        check(n,w,st)
    print("nu: links, c!=0, T-term!=0, odd n (sign tested), signed-B failures, failures")
    for k in sorted(st):print(k,st[k])
