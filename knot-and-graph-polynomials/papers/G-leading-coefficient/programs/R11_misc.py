"""Item 6: the link E. Item 3: planes and curvature tensors. Item 7.1: Lemmas 7.3 and 7.4 on random forms."""
from R11_lib import *
z=[1,2]*6;y=[-2]+[3,4]*6+[2];b=z+y+inv(z)+inv(y)+[-3]
l=Link(5,b);V=jones([(5,b)])[0]
print("E: letters",len(b),"nu",l.nu,"tors",l.tors,"components",perm_components(5,b)[1],"order",order(V),"limit c_2",limit(V,2),"sigma",sig_seifert(5,b)[0])
R=l.R();l.data();print("   R all zero",not any(R.values()),"; Q on K zero",not l.Qelt())
VE=V
def mulp(a,b):
    r=[0]*(len(a[1])+len(b[1])-1)
    for i,x in enumerate(a[1]):
        for k,q in enumerate(b[1]): r[i+k]+=x*q
    return a[0]+b[0],r
P=(0,[1]);o=[]
U=(-1,[-1,0,-1])
for a in range(5):
    X=P
    for bb in range(3): o.append((3*a+bb,order(X)));X=mulp(X,U)
    P=mulp(P,VE)
print("   (nu, order) for aE # U:",o,"all equal ceil(2nu/3):",all(m==-(-2*n//3) for n,m in o))
# curvature tensors: rank of the evaluations on planes
p=1000003;rng=random.Random(1)
def rank(M):
    M=[r[:] for r in M];r=0
    for c in range(len(M[0]) if M else 0):
        i=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if i is None: continue
        M[r],M[i]=M[i],M[r];iv=pow(M[r][c],-1,p);M[r]=[x*iv%p for x in M[r]]
        for k in range(len(M)):
            if k!=r and M[k][c]: f=M[k][c];M[k]=[(x-f*y)%p for x,y in zip(M[k],M[r])]
        r+=1
    return r
for nu in range(2,7):
    pr=list(itertools.combinations(range(nu),2));var=[(i,k) for i in range(len(pr)) for k in range(i,len(pr))];ix={v:i for i,v in enumerate(var)}
    bian=[]
    for a,b1,c,d in itertools.combinations(range(nu),4):
        r=[0]*len(var)
        for (e,f,g,h,s) in ((a,b1,c,d,1),(b1,c,a,d,1),(a,c,b1,d,-1)):
            i,k=sorted((pr.index((e,f)),pr.index((g,h))));r[ix[i,k]]+=s
        bian.append(r)
    ev=[]
    for _ in range(len(var)+10):
        u=[rng.randrange(p) for _ in range(nu)];v=[rng.randrange(p) for _ in range(nu)]
        w=[(u[a]*v[c]-u[c]*v[a])%p for a,c in pr]
        ev.append([w[i]*w[k]*(1 if i==k else 2)%p for i,k in var])
    rb=rank(bian) if bian else 0
    print("nu",nu,"dim S^2(L^2)",len(var),"Bianchi conditions",rb,"curvature tensors",len(var)-rb,"formula",nu*nu*(nu*nu-1)//12,"rank of planes",rank(ev),"planes+Bianchi",rank(ev+bian))
# Lemma 7.3 / 7.4
def pf6(f): # f[a,b] antisymmetric on 6
    s=0
    for m in ((0,1,2,3,4,5),(0,1,2,4,3,5),(0,1,2,5,3,4),(0,2,1,3,4,5),(0,2,1,4,3,5),(0,2,1,5,3,4),(0,3,1,2,4,5),(0,3,1,4,2,5),(0,3,1,5,2,4),(0,4,1,2,3,5),(0,4,1,3,2,5),(0,4,1,5,2,3),(0,5,1,2,3,4),(0,5,1,3,2,4),(0,5,1,4,2,3)):
        inv_=sum(m[i]>m[k] for i in range(6) for k in range(i+1,6));s+=(-1)**inv_*f[m[0],m[1]]*f[m[2],m[3]]*f[m[4],m[5]]
    return s
def sg(q): return (-1)**sum(q[i]>q[k] for i in range(len(q)) for k in range(i+1,len(q)))
def alt2(al):
    E={}
    for I4,x in al.items():
        for J in itertools.combinations(I4,2):
            J2=tuple(k for k in I4 if k not in J);E[sum(1<<k for k in J),sum(1<<k for k in J2)]=x*sg(J+J2)
    return E
for j in (2,3,4,5):
    nu=2*j;g=0;ok=0;T=40 if j<4 else (15 if j==4 else 4)
    for t in range(T):
        al={c:rng.randint(-3,3) for c in itertools.combinations(range(nu),4) if j<5 or rng.random()<.15}
        al={k:v for k,v in al.items() if v}
        tp=top(divpow(alt2(al),j),nu);g=math.gcd(g,int(tp))
        if j==2: x=al.get((0,1,2,3),0);ok+=abs(tp)==3*x*x
        if j==3:
            f={}
            for a,c in itertools.combinations(range(6),2):
                r=tuple(k for k in range(6) if k not in (a,c));f[a,c]=al.get(r,0)*sg((a,c)+r)
            ok+=abs(tp)==6*abs(pf6(f))
    print("j",j,"forms",T,"gcd of Top(alpha^j/j!)",g,"formula of Lemma 7.4 holds" if j<4 else "",ok if j<4 else "")
