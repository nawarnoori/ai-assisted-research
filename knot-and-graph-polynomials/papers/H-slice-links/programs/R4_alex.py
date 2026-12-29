# |a_3| of a 2-component link with linking number 0 from the Wirtinger/Fox matrix over F_p[[u]], t=1+u (own method, any diagram)
P=(1<<61)-1; N=9
def smul(a,b):
    r=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): r[i+j]+=x*b[j]
    return [x%P for x in r]
def sinv(a):
    i0=pow(a[0],-1,P); r=[i0]+[0]*(N-1)
    for k in range(1,N): r[k]=-i0*sum(a[j]*r[k-j] for j in range(1,k+1))%P
    return r
def val(a):
    for k,x in enumerate(a):
        if x: return k
    return N
def alex_lead(D):
    """(valuation, leading coefficient) of the Alexander polynomial at t=1 """
    # arcs: union-find on strand pieces; an arc ends at each undercrossing
    par=[]
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    pos=[]; cr=[]; k=-1
    for e in D.ev:
        i=e[1]
        if e[0]=='u':
            par.append(len(par)); k+=1; g=D.dir[k]; pos[i:i]=[(par[-1],g),(par[-1],-g)]
        elif e[0]=='n': par[f(pos[i][0])]=f(pos[i+1][0]); del pos[i:i+2]
        else:
            # e>0: the strand going from place i+1 to i is over
            (a,da),(b,db)=pos[i],pos[i+1]
            n=len(par); par.append(n)
            if e[2]>0: pos[i],pos[i+1]=(b,db),(n,da); cr.append((b,db,a,n,da,1))   # under strand goes from left to right
            else: pos[i],pos[i+1]=(n,db),(a,da); cr.append((a,da,b,n,db,-1))
    roots=sorted({f(x) for x in range(len(par))}); ix={r:j for j,r in enumerate(roots)}; m=len(roots)
    one=[1]+[0]*(N-1); T=[1,1]+[0]*(N-2); U=[0,1]+[0]*(N-2)
    rows=[]
    for (o,do,lo,hi,du,side) in cr:
        # x_right, x_left relative to the direction of the over strand: x_left_out = O x_right O^-1 type relation:
        # (1-t) O + t*A - B = 0, where A,B are the two under arcs on the two sides of the over strand
        # over strand going up (do=+1): for side=1 it goes right->left upwards; under piece 'lo' (from left below) is on its left, 'hi' on its right
        A,B=(lo,hi) if side==1 else (hi,lo)     # A = arc on the left of the over strand drawn upwards
        if do<0: A,B=B,A
        r=[[0]*N for _ in range(m)]
        for arc,co in ((o,[0,-1]+[0]*(N-2)),(A,T),(B,[-1]+[0]*(N-1))):
            j=ix[f(arc)]; r[j]=[(x+y)%P for x,y in zip(r[j],co)]
        rows.append(r)
    if m>len(rows)+1: return 99,0
    # a component that is never an under strand adds one generator; then all relations are kept
    M=[r[:-1] for r in (rows if m==len(rows)+1 else rows[:-1])]; n=len(M); v=0; lead=1
    for c in range(n):
        best=None
        for i in range(c,n):
            for j in range(c,n):
                w=val(M[i][j])
                if best is None or w<best[0]: best=(w,i,j)
                if w==0: break
            if best[0]==0: break
        w,i,j=best
        if w>=N-2: return 99,0
        if i!=c: M[c],M[i]=M[i],M[c]; lead=-lead
        if j!=c:
            for r in M: r[c],r[j]=r[j],r[c]
            lead=-lead
        p=M[c][c]; v+=w; lead=lead*p[w]%P; q=sinv(p[w:]+[0]*w)
        for i in range(c+1,n):
            x=M[i][c]
            if any(x):
                g=smul(x[w:]+[0]*w,q)
                for j in range(c,n):
                    if any(M[c][j]):
                        s=smul(g,M[c][j]); M[i][j]=[(a-b)%P for a,b in zip(M[i][j],s)]
    if lead>P//2: lead-=P
    return v,lead
