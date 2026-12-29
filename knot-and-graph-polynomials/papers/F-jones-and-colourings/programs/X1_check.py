"""Second method, independent of the exterior algebra: Temperley-Lieb diagrams (planar matchings) with
Laurent polynomials in A, exact integers. Closure of a braid. Prints c_j and |V(e^{i pi/3})|^2, and H by
the Goeritz-free route: rank modulo 3 of the colouring matrix of the braid."""
import sys
from fractions import Fraction
def closure(n,word):
    # diagram: tuple partner of points 0..n-1 (bottom), n..2n-1 (top)
    idd=tuple([i+n for i in range(n)]+[i for i in range(n)])
    memo={}
    def turn(d,i): # put e_i on top; returns new diagram and number of loops
        k=(d,i)
        if k in memo: return memo[k]
        a,b=n+i,n+i+1; d2=list(d); loops=0
        if d[a]==b: loops=1
        else: p,q=d[a],d[b]; d2[p]=q; d2[q]=p; d2[a]=b; d2[b]=a
        memo[k]=(tuple(d2),loops); return memo[k]
    # polynomials in A as dict exponent->int ; use t-normalisation: S=1-h, h=-s e: S=1+s e, S^-1=1+s^-1 e, delta=-(s+1/s)
    st={idd:{0:1}}
    for g in word:
        new={}; i=abs(g)-1; e=1 if g>0 else -1
        for d,p in st.items():
            q=new.setdefault(d,{})
            for k,c in p.items(): q[k]=q.get(k,0)+c
            d2,l=turn(d,i); q=new.setdefault(d2,{})
            for k,c in p.items():
                if l:
                    for z in (1,-1): q[k+e+z]=q.get(k+e+z,0)-c
                else: q[k+e]=q.get(k+e,0)+c
        st={}
        for d,p in new.items():
            p={k:c for k,c in p.items() if c}
            if p: st[d]=p
    tot={}
    for d,p in st.items():
        seen=set(); loops=0
        for a in range(2*n):
            if a in seen: continue
            loops+=1; b=a
            while b not in seen:
                seen.add(b); c=d[b]; seen.add(c); b=c+n if c<n else c-n
        for _ in range(loops-1): 
            q={}
            for k,c in p.items():
                for z in (1,-1): q[k+z]=q.get(k+z,0)-c
            p=q
        for k,c in p.items(): tot[k]=tot.get(k,0)+c
    return {k:c for k,c in tot.items() if c}
def dim3(n,word):
    M=[[int(i==j) for j in range(n)] for i in range(n)]
    for g in word:
        i=abs(g)-1; a,b=M[i],M[i+1]
        if g>0: M[i],M[i+1]=[(2*x-y)%3 for x,y in zip(a,b)],a
        else: M[i],M[i+1]=b,[(2*y-x)%3 for x,y in zip(a,b)]
    R=[[ (M[i][j]-(i==j))%3 for j in range(n)] for i in range(n)]; r=0
    for c in range(n):
        p=next((k for k in range(r,n) if R[k][c]),None)
        if p is None: continue
        R[r],R[p]=R[p],R[r]; f=R[r][c]; R[r]=[x*f%3 for x in R[r]]
        for k in range(n):
            if k!=r and R[k][c]: f=R[k][c]; R[k]=[(x-f*y)%3 for x,y in zip(R[k],R[r])]
        r+=1
    return n-r-1
if __name__=="__main__":
    for f in sys.argv[1:]:
        z=list(map(int,open(f).read().split())); n,word=z[0],z[2:]
        V=closure(n,word); m=min(V); assert all((k-m)%2==0 for k in V)
        co=[0]*((max(V)-m)//2+1)
        for k,c in V.items(): co[(k-m)//2]=c   # polynomial in t
        # value at zeta: zeta^2=zeta-1
        a,b=0,0
        for c in reversed(co): a,b=(-b+c, a+b)  # (a+b z)*z = -b+(a+b)z
        norm=a*a+a*b+b*b
        c=co[:]; out=[]
        for _ in range(n//2+5):  # Taylor at t=-1 by repeated synthetic division
            r=0; q=[]
            for y in reversed(c): r=y-r; q.append(r)
            out.append(q.pop()); c=q[::-1]
        v=lambda a:99 if a==0 else next(k for k in range(999) if a%3**(k+1))
        print(f.split('/')[-1],"d_3 =",dim3(n,word),"|V(zeta)|^2 = 3^%d:"%dim3(n,word),norm==3**dim3(n,word)); print("  c =",out); print("  v_3 =",[v(a) for a in out],flush=True)
