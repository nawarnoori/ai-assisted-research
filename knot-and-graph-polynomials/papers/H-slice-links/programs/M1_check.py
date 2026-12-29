"""Exact check of every identity used in the proof, on random 2-string links with linking number 0 (determinant 0 or not).
Kauffman bracket with integer polynomials; Conway polynomial from the Wirtinger/Fox matrix; Milnor numbers from M1_lib."""
import random,sys
from collections import Counter
from M1_lib import *
from S2_links import Link
def padd(p,q,c=1,s=0):
    for k,v in q.items():
        z=p.get(k+s,0)+c*v
        if z: p[k+s]=z
        else: p.pop(k+s,None)
def pmul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items(): r[a+b]=r.get(a+b,0)+x*y
    return {k:v for k,v in r.items() if v}
D={2:-1,-2:-1}
def bracket(ev,start):                        # start: matching of 2n points; points 0..1 bottom ends kept as labels -1,-2
    st={start:{0:1}}
    def ends(m,i,j):                          # cap positions i,j of state m (tuple: partner position or negative label)
        a,b=m[i],m[j]; l=list(m); loop=(a==j)
        if not loop:
            if a>=0: l[a]=b
            if b>=0: l[b]=a
        return l,loop,(a,b)
    for t,i in ev:
        new={}
        def put(m,p,c=1,s=0): padd(new.setdefault(m,{}),p,c,s)
        for m,p in st.items():
            if t=='u':
                l=[x+2 if x>=i else x for x in m]; l[i:i]=[i+1,i]; put(tuple(l),p)
            else:
                l,loop,(a,b)=ends(m,i,i+1); 
                tie=(a,b)
                q=pmul(p,D) if loop else p
                if t=='n':
                    l=[x-2 if x>i+1 else x for x in l]; del l[i:i+2]
                    put(tuple(l),q)
                else:
                    e=1 if t=='+' else -1
                    put(m,p,1,e)             # vertical smoothing; which exponent belongs to '+' is fixed by the check V(trefoil)
                    l[i],l[i+1]=i+1,i; put(tuple(l),q,1,-e)
        st={m:p for m,p in new.items() if p}
    return st
def tl(ev):                                   # ev: string link word on two strands from two to two points -> (a,b), bracket = a*1+b*e
    st=bracket(ev,(-1,-2)); return st.get((-1,-2),{}),st.get((1,0),{})
def wr(ev,n=2):                               # self-writhes and lk of the string link closed up
    L=Link([('u',0),('u',1)]+ev+[('n',1),('n',0)]); return L
def shift(p,w): return {k-3*w:v*(-1)**(w%2) for k,v in p.items()}
def tpoly(p): assert all(k%4==0 for k in p),p; return {-k//4:v for k,v in p.items()}     # t=A^-4
def at1(p): return sum(v*(-1)**(k%2) for k,v in p.items())
def ucoef(p,n):                               # coefficients of (1+u)^k expansions up to u^n
    from math import comb
    def bi(k,j): return comb(k,j) if k>=0 else (-1)**j*comb(-k+j-1,j)
    return [sum(v*bi(k,j) for k,v in p.items()) for j in range(n+1)]
def div(p,q):                                 # exact division of Laurent polynomials
    p=dict(p); r={}; h=max(q)
    while p:
        k=max(p); c=p[k]; assert c%q[h]==0 and k-h>=-4000; c//=q[h]; r[k-h]=c; padd(p,q,-c,k-h)
    return r
def sub(ev,L,c):                              # keep only component c
    out=[]
    for e,(t,i) in enumerate(ev):
        lev=L.levels[e] if t!='u' else L.levels[e+1]; j=sum(L.comp[h[0]]==c for h in lev[:i])
        x=[L.comp[lev[i][0]]==c,L.comp[lev[i+1][0]]==c]
        if all(x): out.append((t,j))
    return out
def jones(ev):                                # closed diagram, unknot = 1
    L=Link(ev); w=sum(L.sign); st=bracket(ev,()); p=shift(st[()],w); return div(p,D)
P=(1<<61)-1
def conway(ev):                               # coefficients a1,a3,a5 (up to a common sign), a_{2k-1}: Alexander polynomial from the Fox matrix mod P
    L=Link(ev); n=len(L.arccomp); rel=list(L.relations())
    if n!=len(rel): return None
    def det(t):
        M=[]
        for i,o,e,u in rel:
            r=[0]*n
            if e>0: r[o]+=1-t; r[u]+=t; r[i]-=1
            else: r[u]+=1; r[o]+=t-1; r[i]-=t
            M.append([x%P for x in r[1:]])
        M=M[1:]; n1=n-1; d=1
        for c in range(n1):
            k=next((r for r in range(c,n1) if M[r][c]),None)
            if k is None: return 0
            if k!=c: M[c],M[k]=M[k],M[c]; d=-d
            d=d*M[c][c]%P; iv=pow(M[c][c],P-2,P)
            for r in range(c+1,n1):
                f=M[r][c]*iv%P
                if f: M[r]=[(x-f*y)%P for x,y in zip(M[r],M[c])]
        return d%P
    xs=list(range(2,n+3)); ys=[det(x) for x in xs]            # degree <= n-1; Newton interpolation
    c=ys[:]
    for j in range(1,len(xs)):
        for i in range(len(xs)-1,j-1,-1): c[i]=(c[i]-c[i-1])*pow(xs[i]-xs[i-j],P-2,P)%P
    p=[0]
    for i in reversed(range(len(xs))):
        q=[0]+p
        for k,v in enumerate(p): q[k]=(q[k]-xs[i]*v)%P
        q[0]=(q[0]+c[i])%P; p=q
    p=[x if x<P//2 else x-P for x in p]
    while p and p[-1]==0: p.pop()
    while p and p[0]==0: p.pop(0)
    if not p: return [0]*4
    a=[]; g=len(p)-1; assert g%2==1; f={2*k-g:v for k,v in enumerate(p)}     # in powers of t^(1/2); z=t^(1/2)-t^(-1/2)
    co={}
    while f:
        h=max(f); v=f[h]; co[h]=v; z={0:1}
        for _ in range(h): z=pmul(z,{1:1,-1:-1})
        padd(f,z,-v)
    return [co.get(k,0) for k in (1,3,5,7)]+[co]
def rand(n,rnd):
    ev=[]; m=2
    for _ in range(n):
        r=rnd.random()
        if r<.16 and m<8: ev.append(('u',rnd.randint(0,m))); m+=2
        elif r<.32 and m>2: ev.append(('n',rnd.randint(0,m-2))); m-=2
        else: ev.append((rnd.choice('+-'),rnd.randrange(m-1)))
    while m>2: ev.append(('n',rnd.randint(0,m-2))); m-=2
    return ev
def stringtype(ev):                            # strand 1: bottom 0 to top 0, strand 2: bottom 1 to top 1, nothing else, linking number 0
    try: L=wr(ev)
    except (AssertionError,KeyError): return None
    if L.mu!=2 or L.comp[L.levels[2][0][0]]==L.comp[L.levels[2][1][0]]: return None
    top=L.levels[-2] if False else L.levels[len(ev)+2]; bot=L.levels[2]
    if L.comp[top[0][0]]!=L.comp[bot[0][0]] or len(top)!=4: return None
    return L if L.lk()[0][1]==0 else None
def data(ev):
    L=stringtype(ev)
    if L is None: return None
    w=sum(L.sign); a,b=[shift(p,w) for p in tl(ev)]
    full=[('u',0),('u',1)]+ev+[('n',1),('n',0)]; c0=L.comp[L.levels[2][0][0]]; c1=1-c0
    V1,V2=[tpoly(jones(sub(full,L,c))) for c in (c0,c1)]; r={'ev':ev,'V1':V1,'V2':V2,'a':a,'b':b}
    VL=pmul(a,D); padd(VL,b); r['VL']=VL
    VP=dict(a); padd(VP,pmul(b,D)); r['VP']=tpoly(VP)
    r['Vhat']=tpoly({k-2:-v for k,v in VL.items()})        # -s V_L, s=A^-2
    d=dict(r['Vhat']); padd(d,pmul({0:1,1:1},pmul(V1,V2)),-1); r['d']=ucoef(d,6); r['v']=at1(V1)*at1(V2)
    r['det0']=at1(r['Vhat'])==0
    if r['det0']: r['W']=at1(tpoly(div(VL,D))); r['aa']=at1(tpoly(a)); 
    S=[x for x in strings(full,L) if x[0]==2 and x[1]==(0 if L.dir[L.levels[2][0][0]]==1-L.levels[2][0][1] else 2)]
    r['full']=full; r['L']=L; r['S']=S
    return r
if __name__=='__main__':
    tre=[('u',0),('u',1)]+[('+',0)]*3+[('n',1),('n',0)]; print('trefoil from +++',tpoly(jones(tre)))
    rnd=random.Random(int(sys.argv[2])); N=int(sys.argv[1]); C=Counter(); M0=[]
    while C['string links, lk 0']<N:
        ev=rand(rnd.randint(8,20),rnd); 
        if sum(t in '+-' for t,_ in ev)<4: continue
        r=data(ev)
        if r is None: continue
        if len(r['VL'])<=2 and rnd.random()<.95: continue
        C['string links, lk 0']+=1; S=strings(r['full'],r['L']); cut=next((x for x in S if x[0]==2),None)
        d=r['d']; a2=lambda V:-ucoef(V,2)[2]//3
        cw=conway(r['full']); assert d[:3]==[0,0,0],d
        l1,l2=magnus(r['full'],cut,5,r['L']) if cut else (None,None)
        if l1:
            m=l1.get('221',0); s=[sum(v for k,v in l1.items() if len(k)==n+1 and k[-1]=='2') for n in (2,3,4)]
            assert l2.get('112',0)==m and abs(s[0])==abs(m); C['mu(1122) != 0']+=m!=0
            e=(l2.get('21111',0)+l1.get('12222',0))
            assert abs(d[3])==3*abs(m); C['checked d3=+-3mu']+=1
            if m%4==0: assert (s[2]-e)%2==0; C['checked s4=eps1+eps2 for 4|mu']+=1; C['  of these eps1+eps2 odd']+=e%2
            if cw:
                assert cw[0]==0 and abs(cw[1])==abs(m),(cw,m); C['checked a3=+-mu']+=1
                g=abs(cw[1]); q=(lambda x:x%g==0 if g else x==0)
                assert q(s[2]-cw[2]) or q(s[2]+cw[2]); C['checked a5=+-s4 mod a3']+=1
            assert (a2(r['VP'])-a2(r['V1'])-a2(r['V2'])-m)%2==0; C['checked a2(P) parity']+=1
        if r['det0']:
            C['det 0']+=1; Y=r['W']-r['v']; assert (Y+8*d[4])%32==0 and Y%16==0 and d[3]%4==0 and (Y-4*d[3])%32==0 and (r['W']-r['aa'])%8==0 and r['aa']==at1(r['VP'])
            C['det 0, mu != 0']+=d[3]!=0
            if d[3] or Y: M0.append(r)
    for k in C: print(k,C[k])
    n=0
    for _ in range(min(300,len(M0)**2)):
        x,y=rnd.choice(M0),rnd.choice(M0); z=data(x['ev']+y['ev'])
        assert z['det0'] and z['W']==x['aa']*y['W']+y['aa']*x['W']-x['aa']*y['aa'] and z['v']==x['v']*y['v']; n+=1
    print('non-trivial det 0 string links',len(M0),'stacking formula checked',n)
