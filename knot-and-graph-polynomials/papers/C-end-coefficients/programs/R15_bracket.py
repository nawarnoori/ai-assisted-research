# Referee's own bracket program. A diagram is a list of crossings; each crossing is ((a,b,c,d),typ): edge labels at NW,NE,SE,SW.
# typ 'z': A-smoothing joins NW-SW and NE-SE (white type); typ 'e': A-smoothing joins NW-NE and SW-SE. Strands NW-SE and NE-SW.
import sys
from fractions import Fraction
class UF:
    def __init__(s): s.p={}
    def f(s,x):
        s.p.setdefault(x,x)
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b): s.p[s.f(a)]=s.f(b)
cnt=[0]
def new(): cnt[0]+=1; return cnt[0]
def crossing(t): e=[new() for _ in range(4)]; return ([(tuple(e),t)],e,[])   # crossings, ends NW NE SE SW, identifications
def add(T,U): # U to the right
    return (T[0]+U[0],[T[1][0],U[1][1],U[1][2],T[1][3]],T[2]+U[2]+[(T[1][1],U[1][0]),(T[1][2],U[1][3])])
def stack(T,U):
    return (T[0]+U[0],[T[1][0],T[1][1],U[1][2],U[1][3]],T[2]+U[2]+[(T[1][3],U[1][0]),(T[1][2],U[1][1])])
def rational(fr): # positive p/q from white crossings, negative from black ones
    t='z' if fr>0 else 'e'; fr=abs(fr)
    def b(fr):
        if fr==1: return crossing(t)
        if fr>1: return add(b(fr-1),crossing(t))
        return stack(b(1/(1/fr-1)),crossing(t))
    return b(fr)
def montesinos(l):
    T=rational(l[0])
    for x in l[1:]: T=add(T,rational(x))
    return T[0],T[2]+[(T[1][0],T[1][1]),(T[1][3],T[1][2])]
def close(cr,ids):
    u=UF()
    for a,b in ids: u.u(a,b)
    return [(tuple(u.f(x) for x in e),t) for e,t in cr]
def comps(D):
    u=UF()
    for (a,b,c,d),t in D: u.u(a,c); u.u(b,d)
    return len({u.f(x) for e,t in D for x in e})
def padd(p,q,s,c=1):
    for k,v in q.items():
        p[k+s]=p.get(k+s,0)+c*v
        if p[k+s]==0: del p[k+s]
def bracket(D):
    # frontier: state = frozenset of pairs of open labels; contracts crossings in given order
    seen={}
    st={frozenset():{0:1}}
    for (e,t) in D:
        new={}
        A=((e[0],e[3]),(e[1],e[2])); Bs=((e[0],e[1]),(e[3],e[2]))
        if t=='e': A,Bs=Bs,A
        for s,p in st.items():
            for sm,w in ((A,1),(Bs,-1)):
                m={}
                for a,b in s: m[a]=b;m[b]=a
                loops=0
                for a,b in sm:
                    if a==b: loops+=1; continue
                    # glue arc a-b into matching; ends already open get joined
                    x=m.pop(a) if a in m else None
                    if x is not None:
                        if x==b: m.pop(b); loops+=1; continue
                        m.pop(x)
                    else: x=a
                    y=m.pop(b) if b in m else None
                    if y is not None: m.pop(y)
                    else: y=b
                    m[x]=y;m[y]=x
                q=dict((k+w,v) for k,v in p.items())
                for _ in range(loops):
                    r={}; padd(r,q,2,-1); padd(r,q,-2,-1); q=r
                key=frozenset((min(a,b),max(a,b)) for a,b in m.items())
                padd(new.setdefault(key,{}),q,0)
        st=new
    p=st[frozenset()]
    # divide by delta
    q={}; p=dict(p)
    while p:
        k=max(p); c=-p[k]; q[k-2]=c; padd(p,{k:c,k-4:c},0,1)
    return q
def info(D):
    b=bracket(D); return len(D),comps(D),(max(b)-min(b))//4,b[max(b)],b[min(b)]
