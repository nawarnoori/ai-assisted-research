"""The concordant pairs M, M' (Remark 7.12) and L, L' with different orders of V at t=-1, and Sakuma's formula with its sign (Section 10.2).
Written from the definitions, with exact integers; uses only the standard library and none of the other programs. usage: python3 P_pair.py
V: Kauffman states; nullity, |Tors|: action on the free product of groups of order 2;
Delta: Fox calculus on the fundamental group of the double branched cover."""
import sys, itertools
from math import gcd
def padd(a,b):
    r=dict(a)
    for k,v in b.items():
        r[k]=r.get(k,0)+v
        if not r[k]: del r[k]
    return r
def pmul(a,b):
    r={}
    for k,v in a.items():
        for l,u in b.items(): r[k+l]=r.get(k+l,0)+u*v
    return {k:v for k,v in r.items() if v}
D={2:-1,-2:-1}
def jones(w,n):
    """V as polynomial in s=t^(1/2) ; positive letters are positive crossings; states are matchings of 2n points: bottom 0..n-1, top n..2n-1"""
    st={tuple([n+i for i in range(n)]+list(range(n))):{0:1}}
    for g in w:
        i=abs(g)-1; new={}
        for m,p in st.items():
            # sigma: positive crossing = A*1 + A^-1*e  (then <..>, calibrated on the trefoil below)
            a=1 if g>0 else -1
            new[m]=padd(new.get(m,{}),pmul(p,{a:1}))
            x,y=n+i,n+i+1; q=pmul(p,{-a:1}); l=list(m)
            if l[x]==y: q=pmul(q,D)
            else:
                u,v=l[x],l[y]; l[u]=v; l[v]=u; l[x]=y; l[y]=x
            l=tuple(l); new[l]=padd(new.get(l,{}),q)
        st={m:p for m,p in new.items() if p}
    tot={}
    for m,p in st.items():
        seen=set(); c=0
        for i in range(2*n):
            if i in seen: continue
            c+=1; j=i
            while j not in seen:
                seen.add(j); k=m[j]; seen.add(k); j=(k+n)%(2*n)
        for _ in range(c-1): p=pmul(p,D)
        tot=padd(tot,p)
    e=sum(1 if g>0 else -1 for g in w)
    f={-3*e:(-1)**e}; r=pmul(tot,f)       # (-A^3)^(-w)<D>, t=A^-4, s=A^-2
    assert all(k%2==0 for k in r); return {-k//2:v for k,v in r.items()}
def lim(V):
    """order at t=-1 and the limit of V/(t+1)^k at s=i as (re,im)"""
    k0=min(V); par=k0%2; assert all((k-k0)%2==0 for k in V)
    c=[0]*((max(V)-k0)//2+1)
    for k,v in V.items(): c[(k-k0)//2]=v
    o=0
    while sum(v*(-1)**i for i,v in enumerate(c))==0:
        # divide by t+1
        q=[];r=0
        for v in reversed(c): r=v-r; q.append(r)
        assert q[-1]==0; c=list(reversed(q[:-1])); o+=1
    val=sum(v*(-1)**i for i,v in enumerate(c)); u=[(1,0),(0,1),(-1,0),(0,-1)][k0%4]
    return o,(val*u[0],val*u[1])
def show(V): return ' + '.join('%d t^%s'%(v,(str(k//2) if k%2==0 else '%d/2'%k)) for k,v in sorted(V.items()))
def snf(M):
    M=[r[:] for r in M]; d=[]; 
    while M and M[0]:
        nz=[(abs(v),i,j) for i,r in enumerate(M) for j,v in enumerate(r) if v]
        if not nz: d+= [0]*min(len(M),len(M[0])); break
        _,i,j=min(nz); M[0],M[i]=M[i],M[0]
        for r in M: r[0],r[j]=r[j],r[0]
        p=M[0][0]; bad=False
        for r in M[1:]:
            q=r[0]//p
            for k in range(len(r)): r[k]-=q*M[0][k]
            bad|=r[0]!=0
        for k in range(1,len(M[0])):
            q=M[0][k]//p
            for r in M: r[k]-=q*r[0]
            bad|=M[0][k]!=0
        if not bad: d.append(abs(p)); M=[r[1:] for r in M[1:]]
    return d
def word_images(w,n):
    """action of the braid on the free product of n copies of Z/2: images of the generators, as reduced words"""
    X=[[i] for i in range(n)]
    def red(u):
        r=[]
        for z in u:
            if r and r[-1]==z: r.pop()
            else: r.append(z)
        return r
    for g in w:
        i=abs(g)-1; a,b=X[i],X[i+1]
        X[i],X[i+1]=(red(a+b+a),a) if g>0 else (b,red(b+a+b))
    return X
def homology(w,n):
    X=word_images(w,n); rows=[]
    for i in range(n):
        u=X[i]+[i]; r=[0]*n
        for k,z in enumerate(u): r[z]+=(-1)**k
        rows.append(r[1:])
    d=snf(rows); return sum(1 for z in d if z==0)+max(0,n-1-len(d)),[z for z in d if z>1],X
def colour(w,n,X):
    """a primitive integer vector y, y[0]=0, that the relations respect (nullity 1)"""
    from fractions import Fraction as F
    rows=[]
    for i in range(n):
        r=[0]*n
        for k,z in enumerate(X[i]+[i]): r[z]+=(-1)**k
        rows.append([F(v) for v in r[1:]])
    piv=[];m=n-1;R=0
    for c in range(m):
        p=next((k for k in range(R,len(rows)) if rows[k][c]),None)
        if p is None: continue
        rows[R],rows[p]=rows[p],rows[R]; q=rows[R][c]; rows[R]=[v/q for v in rows[R]]
        for k in range(len(rows)):
            if k!=R and rows[k][c]: q=rows[k][c]; rows[k]=[a-q*b for a,b in zip(rows[k],rows[R])]
        piv.append(c);R+=1
    free=[c for c in range(m) if c not in piv]; assert len(free)==1
    y=[F(0)]*m; y[free[0]]=F(1)
    for k,c in enumerate(piv): y[c]=-rows[k][free[0]]
    L=1
    for v in y: L=L*v.denominator//gcd(L,v.denominator)
    y=[int(v*L) for v in y]; g=0
    for v in y: g=gcd(g,v)
    return [0]+[v//g for v in y]
def det(M):
    if not M: return {0:1}
    r={}
    for k,p in enumerate(M[0]):
        if p: r=padd(r,pmul({0:(-1)**k},pmul(p,det([x[:k]+x[k+1:] for x in M[1:]]))))
    return r
def pgcd(a,b):
    # gcd in Z[s]; coefficients from the highest degree down
    if not a or not b: return a or b
    ca,cb=gcd(*a),gcd(*b); a=[v//ca for v in a]; b=[v//cb for v in b]; k=gcd(ca,cb)
    while b:
        if len(a)<len(b): a,b=b,a
        while len(a)>=len(b):
            q,l=a[0],b[0]; a=[l*v-q*(b[i] if i<len(b) else 0) for i,v in enumerate(a)][1:]
            while a and a[0]==0: a=a[1:]
            if a: g=gcd(*a); a=[v//g for v in a]
            else: break
        a,b=b,a
    if a[0]<0: a=[-v for v in a]
    return [k*v for v in a]
def alexander(w,n):
    """Alexander polynomial of the double branched cover (nullity 1); pi_1 is the even subgroup, free on a_i=x_1x_i, with the relations and their conjugates by x_1"""
    from fractions import Fraction; nu,T,X=homology(w,n); y=colour(w,n,X); rows=[]
    for i in range(n):
        for sg in (1,-1):
            u=X[i]+[i]; r=[{} for _ in range(n)]; e=0
            for k,z in enumerate(u):          # x_j x_k = a_j^-1 a_k ; conjugated by x_1: a_j a_k^-1
                eps=(-1 if k%2==0 else 1)*sg; 
                if eps>0: r[z]=padd(r[z],{e:1}); e+=y[z]
                else: e-=y[z]; r[z]=padd(r[z],{e:-1})
            assert e==0; rows.append(r[1:])
    g=[]; m=n-2
    for R in itertools.combinations(range(len(rows)),m):
        for C in itertools.combinations(range(n-1),m):
            d=det([[rows[a][b] for b in C] for a in R])
            if d: k=min(d); g=pgcd(g,[d.get(i,0) for i in range(max(d),k-1,-1)])
    c=g
    if sum(c)<0: c=[-v for v in c]
    assert c==c[::-1],c; d=len(c)-1; h=Fraction(d,2)
    return c,sum(c),sum(v*(k-h)*(k-h-1) for k,v in enumerate(c))   # Delta''(1) for the symmetric form
def perm(w,n):
    p=list(range(n))
    for g in w: i=abs(g)-1; p[i],p[i+1]=p[i+1],p[i]
    return p
def inv(w): return [-g for g in reversed(w)]
if __name__=='__main__':
    print('trefoil',show(jones([1,1,1],2)),' two circles',show(jones([],2)))
    Mw=[1]*12+[-2,-1]*6; ga=[3,-2,-2]; pair={'M':(Mw,3),'M with free strand':(Mw+ga+inv(ga),4),"M'":(Mw+ga+[3]+inv(ga),4)}
    Lw=[2,1,3,2,2,1,3,2,1,1]+[-3]*4; pair['L']=(Lw,4); pair["L'"]=(Lw+[-2,-4,-4,-4,3,4,4,4,2],5)
    for k,(w,n) in pair.items():
        V=jones(w,n); nu,T,_=homology(w,n); print(k,'letters',len(w),'perm',perm(w,n),'| order,limit',lim(V),'| nullity',nu,'torsion',T); print('   V =',show(V))
        if nu==1:
            c,a,b=alexander(w,n); print('   Delta',c,'Delta(1)',a,"Delta''(1)",b,'|Tors|-6Delta\'\'',a-6*b)
    # Sakuma's Theorem 2 with sign
    from itertools import permutations
    def sak(La,lam2):   # La: matrix times 2
        mu=len(La); tot=0
        for p in permutations(range(mu)):
            seen=set();c=0
            for i in range(mu):
                if i not in seen:
                    c+=1
                    while i not in seen: seen.add(i); i=p[i]
            x=1
            for i in range(mu): x*=La[i][p[i]]
            tot+=x*2**(mu-c)                       # 4^mu/2^c prod Lambda = 2^(mu-c) prod 2Lambda
        u=[(1,0),(0,1),(-1,0),(0,-1)][(2*mu-1-lam2)%4]; return mu-1,(tot*u[0],tot*u[1])
    def val(w,n,k):
        o,l=lim(jones(w,n)); assert o>=k; return (k,l) if o==k else (k,(0,0))
    ok=0
    for a in range(-9,10):
        for b in range(-9,10):
            w=[2,1,3,2]*2+[1 if a>0 else -1]*abs(a)+[3 if b>0 else -3]*abs(b)
            assert val(w,4,1)==sak([[a,2],[2,b]],a+b),(a,b); ok+=1
    print('K(a,b): signed formula agrees in',ok,'cases; K(1,-8):',lim(jones([2,1,3,2]*2+[1]+[-3]*8,4)))
    for nm,k,m in (('T(4,4)',2,1),('T(4,8)',2,2),('T(6,6)',3,1),('T(6,12)',3,2)):
        w=list(range(1,2*k))*(2*k*m); r=lim(jones(w,2*k)); print(nm,r,sak([[2*m]*k]*k,2*m*k)); assert r==sak([[2*m]*k]*k,2*m*k)
    for nm,h in (('T(3,6)',1),('T(5,10)',2)):
        v=[1]+[2]*h; La=[[a*b for b in v] for a in v]; w=list(range(1,2*h+1))*(4*h+2); r=lim(jones(w,2*h+1)); q=sak(La,sum(v[i]**2 for i in range(h+1))); print(nm,r,q); assert r==q
