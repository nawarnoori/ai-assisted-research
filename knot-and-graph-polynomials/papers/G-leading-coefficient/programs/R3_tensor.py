"""Independent computation of the tensor R of Sigma.
Sigma is the open book with page F (double cover of the disc with n points, n odd).  pi_1(F)= even words in the
free product of n copies of Z/2 = <y_1..y_n>, free on x_i=y_i y_{i+1}.  Braids act by Artin's formulas.
A 3-chain c_beta in the bar complex of pi_1(F) with boundary phi_#P-P (P = relative fundamental chain of F) becomes a
fundamental cycle of Sigma in the bar complex of pi_1(Sigma)=pi_1(F)/(phi(x)=x).
Classes: homomorphisms a.  Forms: piecewise linear (Whitney) forms on the bar complex:
 a^b is constant on each simplex; eta with d eta=a^b is the Whitney form of a function e on the group with
 e(gh)=e(g)+e(h)-(a(g)b(h)-b(g)a(h))/2, and e must satisfy e(phi(x))=e(x).
Then l(ab;cd)=integral of eta_ab^c^d over the cycle, and R=pi(l).  Nothing of Q, Burau tensors or Johnson maps is used."""
from R3_core import *
import sys,time
def reduce(w):
    o=[]
    for x in w:
        if o and o[-1]==-x:o.pop()
        else:o.append(x)
    return tuple(o)
def y2x(ys):
    """even word in the involutions y_i -> reduced word in x_i=y_i y_{i+1}"""
    o=[]
    for a in range(0,len(ys),2):
        p,q=ys[a],ys[a+1]
        o+= [i for i in range(p,q)] if p<q else [-i for i in range(p-1,q-1,-1)]
    return reduce(o)
def aut(n,g):
    """images of x_1..x_{n-1} under sigma_g^{+-1}, words in x"""
    i=abs(g);im={k:[k] for k in range(1,n+1)}
    if g>0: im[i]=[i,i+1,i];im[i+1]=[i]
    else:   im[i]=[i+1];im[i+1]=[i+1,i,i+1]
    return {k:y2x(im[k]+im[k+1]) for k in range(1,n)}
def app(h,w):
    o=[]
    for x in w:o+= list(h[x]) if x>0 else [-z for z in reversed(h[-x])]
    return reduce(o)
def mul(a,c):return reduce(a+c)
def Pchain(n):
    """2-chain with boundary -[(y1..yn)^2] in the normalised bar complex: {(g,h):coef}"""
    ys=list(range(1,n+1))*2;w=[]
    for a in range(0,2*n,2):
        p,q=ys[a],ys[a+1];w+= [i for i in range(p,q)] if p<q else [-i for i in range(p-1,q-1,-1)]
    C={};pre=()
    for x in w:
        if pre:C[(pre,(x,))]=C.get((pre,(x,)),0)+1
        pre=mul(pre,(x,))
    for x in w:
        if x>0:C[((x,),(-x,))]=C.get(((x,),(-x,)),0)-1
    return C,pre
def clean(C):return {k:v for k,v in C.items() if v and all(k)}
def bd2(C):
    o={}
    for (g,h),v in C.items():
        for t,s in ((h,1),(mul(g,h),-1),(g,1)):
            if t:o[t]=o.get(t,0)+s*v
    return {k:v for k,v in o.items() if v}
def bd3(C):
    o={}
    for (g,h,k),v in C.items():
        for t,s in (((h,k),1),((mul(g,h),k),-1),((g,mul(h,k)),1),((g,h),-1)):
            if all(t):o[t]=o.get(t,0)+s*v
    return {k:v for k,v in o.items() if v}
def fill(C):
    """3-chain T with bd T = C for a 2-cycle C (contracting homotopy of a free group)"""
    T={}
    for (g,h),v in C.items():
        for m in range(1,len(h)):          # peel off letters of h
            t=(g,h[:m],(h[m],));T[t]=T.get(t,0)+v
        # terms [g|h1] and [g h_<m|h_m]-[h_<m|h_m]
        for m in range(len(h)):
            for pre,s in ((mul(g,h[:m]),1),)+(((h[:m],-1),) if m else ()):
                l=h[m]
                if pre and pre[-1]==-l:
                    q=pre[:-1];t=(q,(-l,),(l,));T[t]=T.get(t,0)-s*v
                    if l>0:
                        t=((l,),(-l,),(l,));T[t]=T.get(t,0)+s*v
    return clean(T)
_c={}
def cchain(n,g):
    if (n,g) not in _c:
        C,bw=Pchain(n);h=aut(n,g);assert app(h,bw)==bw
        D={k:-v for k,v in C.items()}
        for (a,c),v in C.items():
            t=(app(h,a),app(h,c));D[t]=D.get(t,0)+v
        D=clean(D);assert not bd2(D);T=fill(D);R=bd3(T);assert R==D,(n,g)
        _c[(n,g)]=(h,T)
    return _c[(n,g)]
def hom(a,w):return sum(a[x-1] if x>0 else -a[-x-1] for x in w)
def efun(E,a,b_,w):
    """value of e on a word, with e(x_i)=E_i"""
    e=A=B=0
    for x in w:
        i=abs(x)-1;s=1 if x>0 else -1
        ea,eb,ee=s*a[i],s*b_[i],s*E[i]
        e=e+ee-Fr(A*eb-B*ea,2);A+=ea;B+=eb
    return e
def solve(M,rhs):
    n=len(M);m=len(M[0]);A=[[Fr(x) for x in r]+[Fr(q) for q in rr] for r,rr in zip(M,rhs)];piv=[];r=0
    for c in range(m):
        p=next((i for i in range(r,n) if A[i][c]),None)
        if p is None:continue
        A[r],A[p]=A[p],A[r];d=A[r][c];A[r]=[x/d for x in A[r]]
        for i in range(n):
            if i!=r and A[i][c]:
                f=A[i][c];A[i]=[x-f*z for x,z in zip(A[i],A[r])]
        piv.append(c);r+=1
    for i in range(r,n):assert not any(A[i][m:]),"cup product not zero"
    k=len(rhs[0]);X=[[Fr(0)]*k for _ in range(m)]
    for i,c in enumerate(piv):X[c]=A[i][m:]
    return X
def tensor(n,w,ks):
    """l on the classes with colour vectors ks (fixed by the braid w); returns function l(i,j,k,l)"""
    nu=len(ks);cl=[[Fr(k[i+1]-k[i]) for i in range(n-1)] for k in ks]
    prs=list(combinations(range(nu),2))
    # values at successive levels: letters are applied from the last to the first, as in y -> By
    lv=[(None,cl)];cur=cl
    seq=list(reversed(w))
    for g in seq:
        h,_=cchain(n,g);cur=[[hom(a,h[i+1]) for i in range(n-1)] for a in cur];lv.append((g,cur))
    assert cur==cl
    # transport of E is affine: find E with E(phi x)=E(x)
    def run(E0,quad=True):
        E=E0;out=[E]
        for m,g in enumerate(seq):
            h,_=cchain(n,g);c=lv[m][1]
            E=[[efun(E[q],c[i],c[j],h[k+1]) if quad else hom(E[q],h[k+1]) for k in range(n-1)] for q,(i,j) in enumerate(prs)];out.append(E)
        return out
    z=run([[Fr(0)]*(n-1) for _ in prs])[-1]
    M=[]
    for k in range(n-1):
        c=[Fr(int(i==k)) for i in range(n-1)]
        for g in seq:c=[hom(c,cchain(n,g)[0][i+1]) for i in range(n-1)]
        M.append(c)
    # E_final_k = sum_i E_i M[i][k] + z_k = E_k
    Mt=[[M[i][k]-(i==k) for i in range(n-1)] for k in range(n-1)]
    X=solve(Mt,[[-z[q][k] for q in range(len(prs))] for k in range(n-1)])
    Es=run([[X[k][q] for k in range(n-1)] for q in range(len(prs))]);assert Es[-1]==Es[0]
    L=[[Fr(0)]*len(prs) for _ in prs]
    for m,g in enumerate(seq):
        c=lv[m][1];E=Es[m]
        for (x1,x2,x3),v in cchain(n,g)[1].items():
            e01=x1;e12=x2;e23=x3;e02=mul(x1,x2);e13=mul(x2,x3);e03=mul(e02,x3)
            H=[(hom(a,e01),hom(a,e02),hom(a,e03)) for a in c]
            ws=[]
            for q,(i,j) in enumerate(prs):
                f=lambda t:efun(E[q],c[i],c[j],t)
                a01,a12,a23,a02,a13,a03=map(f,(e01,e12,e23,e02,e13,e03));s=a01+a02+a03
                # W(e)=sum e_ij(li dlj-lj dli); average of li is 1/4
                ws.append((s+a01-a12-a13,s+a02+a12-a23,s+a03+a13+a23))
            for q2,(k,l) in enumerate(prs):
                a,d=H[k],H[l]
                cr=(a[1]*d[2]-a[2]*d[1],a[2]*d[0]-a[0]*d[2],a[0]*d[1]-a[1]*d[0])
                if any(cr):
                    for q in range(len(prs)):
                        L[q][q2]+=v*(ws[q][0]*cr[0]+ws[q][1]*cr[1]+ws[q][2]*cr[2])/24
    ix={p:q for q,p in enumerate(prs)}
    def l(i,j,k,m):
        if i==j or k==m:return Fr(0)
        s=1
        if i>j:i,j,s=j,i,-s
        if k>m:k,m,s=m,k,-s
        return s*L[ix[(i,j)]][ix[(k,m)]]
    return l
def proj(l):
    return lambda a,b_,c,d:Fr(1,3)*(2*l(a,b_,c,d)-l(b_,c,a,d)-l(c,a,b_,d))
if __name__=="__main__":
    from R3_AB import sample,dot
    print("T(3,6) l(ab;ab):",tensor(3,[1,2]*6,Braid(3,[1,2]*6).K())(0,1,0,1),"  mirror:",tensor(3,[-1,-2]*6,Braid(3,[-1,-2]*6).K())(0,1,0,1))
    rng=random.Random(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time();st={}
    while time.time()-t0<T:
        n,w=sample(rng)
        if n%2==0 or not w or len(w)>50:continue
        B=Braid(n,w);nu=B.nu
        if nu<2:continue
        if nu==2 and st.get(2,[0])[0]>150:continue
        ks=B.K();fs=[form(k) for k in ks];l=tensor(n,w,ks);R=proj(l);r=st.setdefault(nu,[0]*8);r[0]+=1
        nz=False;pl=mi=True;half=True;sym=True
        for i,j in combinations(range(nu),2):
            for k,m in combinations(range(nu),2):
                q=B.Q(fs[i],fs[j],ks[k],ks[m]);x=12*R(i,j,k,m)
                sym&=(l(i,j,k,m)==l(k,m,i,j))
                nz|=q!=0;pl&=(q==x);mi&=(q==-x);r[6]+=q!=0
                if l(i,j,k,m).denominator>2:r[7]+=1
        r[1]+=nz;r[2]+=B.tors>1
        if nz:r[3]+=pl;r[4]+=mi
        if not(pl or mi) or not sym:r[5]+=1;print("FAIL",n,w,nu,sym,flush=True)
    print("nu: links, Q!=0, torsion, Q=+12R_prog, Q=-12R_prog, failures, nonzero entries, entries l with denominator>2")
    for k in sorted(st):print(k,st[k])
