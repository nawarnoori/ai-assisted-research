"""Item 5: isotropic vectors fixed by s1 over F_4, F_9, F_25, and a search for braids that keep their lines.
v = c1 + (1+t) c2 + t z c3, w = z - 1, <v,v> = 0 iff w wbar = -(t+1/t)."""
import itertools
class Fq:
    """F_p[x]/(x^2 - r x - s); elements are pairs."""
    def __init__(S,p,r,s): S.p,S.r,S.s=p,r,s; S.el=[(a,b) for a in range(p) for b in range(p)]
    def ad(S,a,b): return ((a[0]+b[0])%S.p,(a[1]+b[1])%S.p)
    def mu(S,a,b):
        h=a[1]*b[1]; return ((a[0]*b[0]+h*S.s)%S.p,(a[0]*b[1]+a[1]*b[0]+h*S.r)%S.p)
    def pw(S,a,n):
        r=(1,0)
        for _ in range(n): r=S.mu(r,a)
        return r
    def inv(S,a): return S.pw(a,S.p**2-2)
    # Laurent polynomials: dict exponent -> element
    def A(S,x,y,sh=0,c=(1,0)):
        r=dict(x)
        for e,a in y.items():
            v=S.ad(r.get(e+sh,(0,0)),S.mu(a,c))
            if v!=(0,0): r[e+sh]=v
            else: r.pop(e+sh,None)
        return r
    def M(S,x,y):
        r={}
        for e,a in y.items(): r=S.A(r,x,e,a)
        return r
def act(S,g,v):
    v=list(v); i=abs(g)-1; m1=((-1)%S.p,0); new=dict() 
    c=v[i]; L=v[i-1] if i>0 else {}; R=v[i+1] if i<2 else {}
    # s_i: c_i -> -t c_i, c_{i+1} -> c_{i+1}+c_i, c_{i-1} -> c_{i-1}+t c_i
    if g>0: n=S.A({},c,1,m1); n=S.A(n,R); n=S.A(n,L,1)
    else:   n=S.A({},c,-1,m1); n=S.A(n,R,-1); n=S.A(n,L)
    v[i]=n; return v
def app(S,w,v):
    for g in reversed(w): v=act(S,g,v)
    return v
def norm(S,v):
    m=min(e for x in v for e in x); f=next(x for x in v if x); k=S.inv(f[min(f)])
    return tuple(tuple(sorted((e-m,S.mu(a,k)) for e,a in x.items())) for x in v)
def bar(x,S,fro): return {-e:(S.pw(a,S.p) if fro else a) for e,a in x.items()}
one={0:(1,0)}
def make(S,num,den):
    """v times den, for w = num/den."""
    t1={0:(1,0),1:(1,0)}; z=S.A(den,num)
    return [dict(den),S.M(t1,den),S.A({},z,1)]
def isotropic(S,num,den,fro):
    m1=((-1)%S.p,0); rhs={1:m1,-1:m1}
    return S.M(num,bar(num,S,fro))==S.M(rhs,S.M(den,bar(den,S,fro)))
def vectors():
    S=Fq(2,1,1); om=(0,1); n1={0:(1,0),1:(1,0)}      # F_4
    yield 'F_2 in F_4, the vector of the paper',S,n1,one,0
    yield 'F_4, w=(1+t) t (t+om)/(1+om t)',S,S.M(n1,{2:(1,0),1:om}),{0:(1,0),1:om},0
    yield 'F_4, Frobenius in the involution, w=om(1+t)',S,S.M(n1,{0:om}),one,1
    for p,r,s in((3,0,2),(5,0,2)):
        S=Fq(p,r,s); m1=(p-1,0)
        for i in S.el:
            for c in S.el:
                for fro in(0,1):
                    if c==(0,0): continue
                    num={1:c,0:S.mu(m1,S.mu(c,i))}
                    if isotropic(S,num,one,fro) and (c[1] or i[1] or fro==0): yield f'F_{p*p}, w=c(t-i), i={i}, c={c}'+(', Frobenius' if fro else ''),S,num,one,fro
A=[1,-3];B=[2,1,-3,-2];inv=lambda w:[-g for g in reversed(w)]
LET={1:A,-1:inv(A),2:B,-2:inv(B)}
U=[-1,2,2,1,2,2,1,2,2,2,1,2,2,2,1,2,-1,2,-1,-1]
def eqline(S,x,y): return norm(S,x)==norm(S,y)
R=8
seen=set()
for nm,S,num,den,fro in vectors():
    v=make(S,num,den)
    key=(S.p,norm(S,v),fro)
    if key in seen: continue
    seen.add(key)
    assert isotropic(S,num,den,fro) and act(S,1,v)==v
    in_p=all(a[1]==0 for x in v for a in x.values())
    # lines of all reduced words of length <= R in a,b; a coincidence gives a word of length <= 2R keeping a line of v
    d={norm(S,v):()}; lay=[((),v)]; hits=[]; cnt=1
    for _ in range(R):
        nx=[]
        for w,x in lay:
            for l in LET:
                if w and w[0]==-l: continue
                y=app(S,LET[l],x); w2=(l,)+w; cnt+=1; k=norm(S,y)
                if k in d: hits.append((w2,d[k]))
                else: d[k]=w2
                nx.append((w2,y))
        lay=nx
        if hits: break
    msg=f'{nm}: isotropic, fixed by s1; z over F_p(t): {in_p}; words {cnt}, coincidences {len(hits)}'
    if S.p==2 and in_p:
        w=[g for l in U for g in LET[l]]; msg+=f'; u fixes v: {app(S,w,v)==v}'
    print(msg,flush=True)
# all braid words up to length 8 in s1,s2,s3: which satisfy the three hypotheses?
def hyp(S,w,v):
    if app(S,w,v)!=v: return False
    c1=[one,{},{}]; y=app(S,w,c1); y[0]=S.A(y[0],{0:((-1)%S.p,0)})
    # y must be a multiple of v over the field of fractions: all 2x2 minors vanish
    return all(S.M(y[i],v[j])==S.M(y[j],v[i]) for i in range(3) for j in range(i))
def ident(S,w): return all(app(S,w,[one if i==j else {} for j in range(3)])==[one if i==j else {} for j in range(3)] for i in range(3))
seen=set()
for nm,S,num,den,fro in vectors():
    v=make(S,num,den); k=(S.p,norm(S,v),fro)
    if k in seen or len([1 for q in seen if q[0]==S.p])>=3: continue
    seen.add(k); fixv=ok=non=0; tot=0
    st=[((),v)]
    for _ in range(7):
        nx=[]
        for w,x in st:
            for g in(1,-1,2,-2,3,-3):
                if w and w[0]==-g: continue
                w2=(g,)+w; y=act(S,g,x); tot+=1; nx.append((w2,y))
                if y==v:
                    fixv+=1
                    if hyp(S,list(w2),v):
                        ok+=1; non+= not ident(S,list(w2))
        st=nx
    print(f'{nm}: {tot} braid words of length <=7; fix v: {fixv}; all hypotheses: {ok}; of these not the identity: {non}',flush=True)
S=Fq(2,1,1); v=make(S,{0:(1,0),1:(1,0)},one); w=[g for l in U for g in LET[l]]
print('control: u over F_2 satisfies all hypotheses and is not the identity:',hyp(S,w,v),not ident(S,w))
