# Lemma 2 (form phi, lifting by 3-moves) and Lemma 8 (cutting, value at zeta) on closed braids with d=4.
import sys; sys.argv=['x',sys.argv[1],sys.argv[2],'0']+sys.argv[3:]
exec(open(__file__.replace('H1_cut','H1_general')).read().split("done=0")[0])
def Vt(ops,n,t):
    M=np.eye(1<<n,dtype=complex); idx=np.arange(1<<n)
    for kind,i in reversed(ops):
        b0_,b1=1<<i,1<<(i+1); a=idx[((idx&b0_)!=0)&((idx&b1)==0)]; c=a^b0_^b1
        w=t*M[a]+M[c]
        if kind=='h': M_=np.zeros_like(M); M_[a]=w; M_[c]=w; M=M_
        else:
            f=1 if kind=='s' else 1/t
            M[a]=M[a]-f*w; M[c]=M[c]-f*w
    return sum(t**bin(A).count('1')*M[A,A] for A in range(0,1<<n,2))
ops=lambda w:[('s' if g>0 else 'S',abs(g)-1) for g in w]
cnt=int(sys.argv[4]); done=0
while done<cnt:
    w=randbraid(n-5); B,c,_,D,ys,kap,ks,cov=an(w,3)
    if c!=4: continue
    done+=1; Om=form(n)
    # four arcs g_j, i_j with independent functionals on K
    arcs=[]; vs=[]
    while len(arcs)<4:
        gg=rnd(n,random.randint(0,n)); i=random.randint(1,n-1); e=np.zeros(n,dtype=object); e[i-1]=e[i]=1
        v=burau(gg,n,10**15).dot(e); v=np.array([(int(x)+5*10**14)%10**15-5*10**14 for x in v],dtype=object)
        F=np.array([[int(u.dot(Om).dot(k))%3 for k in ks] for u in vs+[v]],dtype=object)
        if any(idet(F[:,cc])%3 for cc in itertools.combinations(range(4),len(F))): arcs.append((gg,i)); vs.append(v)
    X_=lambda j:ops(arcs[j][0])+[('h',arcs[j][1]-1)]+ops([-a for a in reversed(arcs[j][0])])
    val=[]
    for r in range(5):
        o=[]; 
        for j in range(r): o+=X_(j)
        val.append(Vt(ops(w)+o,n,z))
    for r in range(4):
        chk('V_0/V_inf = 1+1/zeta',abs(val[r]/val[r+1]-(1+1/z))<1e-6); chk('|V|^2=3^(d-|J|)',abs(abs(val[r])**2-3**(4-r))<1e-6)
    o=[]
    for j in range(4): o+=X_(j)
    c0=Vt(ops(w)+o,n,-1.0).real
    K=np.array(kap); alt=np.array([(-1)**i for i in range(n)],dtype=object); K2=np.array([(v-v[0]*alt)%3 for v in cov])
    for cols in itertools.combinations(range(1,n),4):
        d1=idet(K[:,cols])
        if d1%3: d2=idet(K2[:,cols]); break
    if abs(c0)<1e9: chk('V_4cuts(-1) = D mod 3',(round(c0)-D*d2*d1)%3==0)
    # form phi and lifting
    lift=lambda w:None
    def phi(w):
        B=burau(w,n,9); return np.array([[int(a.dot(Om).dot(B.dot(b)-b))%9 for b in ks] for a in ks],dtype=object)
    f=phi(w); chk('phi divisible by 3, symmetric',not np.any(f%3) and not np.any((f-f.T)%9))
    rk=lambda f:local_smith(np.array(f//3,dtype=object),3)[0]
    V=calV(w,n); r0=(V[4]-V[2]//3)*(V[2]//3)%3; w9=list(w); tr=0
    while np.any(f%9) and tr<5000:
        tr+=1; gg=rnd(n,random.randint(0,2*n)); i=random.randint(1,n-1); s=random.choice([1,-1])
        e=np.zeros(n,dtype=object); e[i-1]=e[i]=1; v=burau(gg,n,9).dot(e)
        l=np.array([int(v.dot(Om).dot(k)) for k in ks],dtype=object); f2=(f+3*s*np.outer(l,l))%9
        if rk(f2)>rk(f) or (rk(f2)==rk(f) and random.random()<.9): 
            w9=w9+conj([s*i]*3,gg); f=f2
            if tr<40 : chk('change of phi = 3 eps <v,k><v,k\'>',not np.any((phi(w9)-f)%9))
    if not np.any(f%9):
        chk('lifted link has four invariant factors divisible by 9',an(w9,9)[2])
        if len(w9)<4000: W=calV(w9,n); chk('rho unchanged',((W[4]-W[2]//3)*(W[2]//3)-r0)%3==0)
    else: st['lift not found by random search']+=1
print('strands',n,dict(st)); print('failures',dict(bad))
