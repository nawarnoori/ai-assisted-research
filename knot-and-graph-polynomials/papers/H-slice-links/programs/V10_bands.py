"""Certified equality of the links: f294 without its last two crossings, and BDbor.
Every step is one Reidemeister-type move whose pattern is checked, or an isomorphism of oriented plane diagrams on the sphere.
An event is (letter, place). Moves on words:
 C  exchange of the heights of two events that do not touch;   R2 removal or insertion of a crossing and its inverse;
 R3 braid relation;  S  a strand slides past the end of a minimum or maximum (u_i s_{i+1}^e = u_{i+1} s_i^-e, s_{i+1}^e n_i = s_i^-e n_{i+1});
 A  a strand passes over or under a whole maximum or minimum (this is S together with R2)."""
import sys
from collections import deque
from V9_diagram import FIVE, parse
IN={'u':0,'n':2,'+':2,'-':2}; OUT={'u':2,'n':0,'+':2,'-':2}; opp={'+':'-','-':'+'}
def swap(x,y):
    r=[]
    (a,i),(b,j)=x,y
    if j>=i+OUT[a]: r.append(((b,j-OUT[a]+IN[a]),(a,i)))
    if j+IN[b]<=i: r.append(((b,j),(a,i-IN[b]+OUT[b])))
    return r
def moves(w,n):
    """all words that arise from w by one move; n = number of strands at the bottom"""
    h=[n]
    for a,i in w: h.append(h[-1]+OUT[a]-IN[a])
    for p in range(len(w)-1):
        x,y=w[p],w[p+1]
        for r in swap(x,y): yield w[:p]+r+w[p+2:],'C'
        if x[0] in opp and y==(opp[x[0]],x[1]): yield w[:p]+w[p+2:],'R2'
        if x[0]=='u' and y[0] in opp:
            if y[1]==x[1]+1: yield w[:p]+(('u',x[1]+1),(opp[y[0]],x[1]))+w[p+2:],'S'
            if y[1]==x[1]-1: yield w[:p]+(('u',x[1]-1),(opp[y[0]],x[1]))+w[p+2:],'S'
        if y[0]=='n' and x[0] in opp:
            if x[1]==y[1]+1: yield w[:p]+((opp[x[0]],y[1]),('n',y[1]+1))+w[p+2:],'S'
            if x[1]==y[1]-1: yield w[:p]+((opp[x[0]],y[1]),('n',y[1]-1))+w[p+2:],'S'
        if p+2<len(w):
            z=w[p+2]
            if x[0] in opp and y[0] in opp and z[0] in opp and x[1]==z[1] and abs(x[1]-y[1])==1 and not(x[0]==z[0]!=y[0]):
                yield w[:p]+((z[0],y[1]),(y[0],x[1]),(x[0],y[1]))+w[p+3:],'R3'
            # A, removing two crossings:  s_{i+1}^e s_i^e n_{i+1} = n_i ;  s_i^e s_{i+1}^e n_i = n_{i+1}
            if z[0]=='n' and x[0]==y[0] and x[0] in opp:
                if z[1]==y[1]+1==x[1]: yield w[:p]+(('n',y[1]),)+w[p+3:],'A'
                if z[1]==x[1]==y[1]-1: yield w[:p]+(('n',y[1]),)+w[p+3:],'A'
            # u_i s_{i+1}^e s_i^e = u_{i+1} ;  u_{i+1} s_i^e s_{i+1}^e = u_i
            if x[0]=='u' and y[0]==z[0] and y[0] in opp:
                if y[1]==x[1]+1 and z[1]==x[1]: yield w[:p]+(('u',x[1]+1),)+w[p+3:],'A'
                if y[1]==x[1]-1 and z[1]==x[1]: yield w[:p]+(('u',x[1]-1),)+w[p+3:],'A'
    for p,(a,i) in enumerate(w): # A, inserting two crossings
        for e in opp:
            if a=='n':
                if h[p]>i+2: yield w[:p]+((e,i+1),(e,i),('n',i+1))+w[p+1:],'A'
                if i>0: yield w[:p]+((e,i-1),(e,i),('n',i-1))+w[p+1:],'A'
            if a=='u':
                if i>0: yield w[:p]+(('u',i-1),(e,i),(e,i-1))+w[p+1:],'A'
                if h[p]>i: yield w[:p]+(('u',i+1),(e,i),(e,i+1))+w[p+1:],'A'
def path(a,b,n,maxlen):
    """shortest sequence of moves from a to b, by a search from both ends"""
    P={a:None}; Q={b:None}; fp,fq=[a],[b]
    while fp and fq:
        side=len(fp)<=len(fq); D,E,f=(P,Q,fp) if side else (Q,P,fq); g=[]
        for w in f:
            for v,k in moves(w,n):
                if len(v)>maxlen or v in D: continue
                D[v]=w; g.append(v)
                if v in E:
                    l=[v]
                    while P[l[-1]] is not None: l.append(P[l[-1]])
                    l=l[::-1]
                    while Q[l[-1]] is not None: l.append(Q[l[-1]])
                    return l
        if side: fp=g
        else: fq=g
    return None
def up(w,d): return tuple((a,i+d) for a,i in w)
def clasp(j,s): return (('u',j+1),(s,j),(s,j+2),('n',j+1))
cache={}
def local(s,e,right):
    """clasp on the places 0,1 and a strand at 2 that crosses both to the left (right=True), or clasp on 1,2 and a strand at 0"""
    k=(s,e,right)
    if k not in cache:
        a=clasp(0,s)+((e,1),(e,0)) if right else clasp(1,s)+((e,0),(e,1)); b=((e,1),(e,0))+clasp(1,s) if right else ((e,0),(e,1))+clasp(0,s)
        l=path(a,b,3,8); assert l,"no path"
        for x,y in zip(l,l[1:]): assert any(v==y for v,_ in moves(x,3)) or any(v==x for v,_ in moves(y,3))
        cache[k]=l; print("local slide",k,"in",len(l)-1,"moves")
    return cache[k]
# ---- oriented plane diagrams: darts 4c+0..3 = bottom left, bottom right, top right, top left (counterclockwise)
def plane(w):
    al={}; cur=[]; over=[]
    par={}
    def link(x,y): par.setdefault(x,[]).append(y); par.setdefault(y,[]).append(x)
    k=0
    for a,i in w:
        if a=='u': cur[i:i]=[('m',k,0),('m',k,1)]; link(('m',k,0),('m',k,1)); k+=1
        elif a=='n': link(cur[i],cur[i+1]); del cur[i:i+2]
        else:
            c=len(over); over.append(a=='+'); link(cur[i],4*c); link(cur[i+1],4*c+1); cur[i]=4*c+3; cur[i+1]=4*c+2
    assert not cur
    for d in range(4*len(over)):
        p,q=d,par[d][0]
        while not isinstance(q,int):
            nb=par[q][:]; nb.remove(p); p,q=q,nb[0]
        al[d]=q
    return al,over
def same(w1,w2):
    """isomorphism of oriented plane diagrams on the sphere with the upper strands; the diagrams must be connected"""
    (a,o),(b,q)=plane(w1),plane(w2); N=len(a)
    if N!=len(b): return False
    top=lambda ov,d: (d%2==0)==ov[d//4]
    rot=lambda d:4*(d//4)+(d+1)%4
    for d0 in range(N):
        f={0:d0}; st=[0]; ok=True
        while st and ok:
            x=st.pop()
            if top(o,x)!=top(q,f[x]): ok=False
            for g,h in((rot,rot),(a.get,b.get)):
                y,z=g(x),h(f[x])
                if y in f: ok&=f[y]==z
                else: f[y]=z; st.append(y)
        if ok and len(f)==N and len(set(f.values()))==N: return True
    return False
if __name__=="__main__":
    W={k:tuple(parse(v)) for k,v in FIVE.items()}
    f=W['f294']; cut=[p for p in range(len(f)-1) if f[p:p+2]==(('-',3),('-',1))][-1]; f0=f[:cut]+f[cut+2:]; B=W['BDbor']
    print("removed letters",f[cut:cut+2],"then",f[cut+2:])
    U=tuple(('u',i) for i in range(6)); V=tuple(('n',i) for i in reversed(range(6))); beta=f0[6:30]
    C={j:(clasp(j,'+'),clasp(j,'-')) for j in (0,2,4)}
    assert f0==U+beta+sum((C[j][0]+C[j][1] for j in (0,2,4)),())+V; print("f294 without the two crossings is literally u0..u5, 24 crossings, 6 clasps, n5..n0")
    print("control: same plane diagram as BDbor before the slide:",same(f0,B))
    # rotate the last clasp (places 4,5, sign -) around the closure
    rest=C[0][0]+C[0][1]+C[2][0]+C[2][1]+C[4][0]
    w=U+C[4][1]+beta+rest+V; assert same(f0,w); print("step 1: the last clasp goes around the closing arcs: isomorphic plane diagrams")
    pos=6; j=4; s='-'; count=0; blocks=[beta[4*k:4*k+4] for k in range(6)]
    for b in blocks:
        e=b[0][0]; m=b[0][1]; assert sorted(b)==sorted(((e,m),(e,m-1),(e,m+1),(e,m))) and b[0]==b[3]==(e,m)
        here=w[pos:pos+4]; assert here==clasp(j,s) and w[pos+4:pos+8]==b
        if j not in (m-1,m+1): # does not touch: only exchanges of heights
            t=b+clasp(j,s); q=w[:pos]+t+w[pos+8:]; l=here+b; 
            for y in range(4):
                for x in range(4):
                    p=y+3-x; r=[z for z in swap(l[p],l[p+1])]; l=l[:p]+r[0]+l[p+2:]; count+=1
            assert l==t; w=q; pos+=4; continue
        right=j==m-1; o=((e,m),(e,m-1),(e,m+1),(e,m)) if right else ((e,m),(e,m+1),(e,m-1),(e,m))
        if o!=b: assert (o[2],o[1])==(b[1],b[2]) and ((b[2],b[1]) in swap(b[1],b[2])); count+=1
        l=here+o
        for half in (0,1):
            base=j if right else j-1; step=local(s,e,right); a0=2*half
            assert up(step[0],base)==l[a0:a0+6]
            count+=len(step)-1; l=l[:a0]+up(step[-1],base)+l[a0+6:]; j+=1 if right else -1
        assert l==o+clasp(j,s); w=w[:pos]+l+w[pos+8:]; pos+=4
    assert j==4; print("step 2: the clasp passed all 24 crossings and is on the places 4,5 again;",count,"moves, each checked")
    print("step 3: the word now has the clasp before the clasps of the other places:",same(w,B),"= same plane diagram as BDbor")
    g=W['fuse3Bor46']; t=" ".join(a+str(i) for a,i in g)
    t2=t.replace("+0 -7 n3 u3 +7 -0 n9 u9","+0 -7 +7 -0").replace("+1 +2 +0 n3 u3 +1","+1 +2 +0 +1"); assert t2.count("+0 -7 +7 -0")==1
    print("fuse3Bor46 without the three bands and the two cancelling pairs is literally BDbor:",tuple(parse(t2.replace("+0 -7 +7 -0 ","")))==B)
    t=" ".join(a+str(i) for a,i in W['fuse3Wh10']); print("fuse3Wh10 without n1 u1 is literally BDwhitehead:",tuple(parse(t.replace("n3 n1 u1 u3","n3 u3")))==W['BDwhitehead'])
    # number of components after each band
    from V9_diagram import diagram
    nc=lambda w:len(diagram(list(w))[2]); full=" ".join(a+str(i) for a,i in g); s1=full.replace("+0 -7 n3 u3","+0 -7"); s2=s1.replace("n9 u9 ",""); s3=s2.replace("+0 n3 u3 +1","+0 +1")
    print("components, removing one band after the other: fuse3Bor46",[nc(parse(x)) for x in (full,s1,s2,s3)],"f294",[nc(f),nc(f[:cut]+f[cut+1:]),nc(f0)],"fuse3Wh10",[nc(W['fuse3Wh10']),nc(W['BDwhitehead'])])
