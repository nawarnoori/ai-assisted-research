"""Reads diagram words (same letters as in the paper) and closed braids; gives crossings with Wirtinger arcs."""
def parse(s): return [(x[0],int(x[1:])) for x in s.split()]
def closure(n,b): return [('u',i) for i in range(n)]+[('+' if x>0 else '-',abs(x)-1) for x in b]+[('n',i) for i in reversed(range(n))]
def diagram(w):
    """returns (number of arcs, component of each arc, passages): passages[c] = list of (arc in, over arc, sign, arc out) in the order of the orientation"""
    nxt={}; prv={}; cur=[]; N=0; cr=[]
    # segments; ends (seg,0)=bottom,(seg,1)=top; join pairs of ends
    join={}
    def new():
        nonlocal N; N+=1; return N-1
    for k,i in w:
        if k=='u': a,b=new(),new(); join[(a,0)]=(b,0); join[(b,0)]=(a,0); cur[i:i]=[a,b]
        elif k=='n': a,b=cur[i],cur[i+1]; join[(a,1)]=(b,1); join[(b,1)]=(a,1); del cur[i:i+2]
        else:
            p,q=cur[i],cur[i+1]; p2,q2=new(),new()
            for x,y in((p,p2),(q,q2)): join[(x,1)]=(y,0); join[(y,0)]=(x,1)
            cr.append((p,p2,q,q2,k=='+')); cur[i],cur[i+1]=q2,p2
    assert not cur
    under={}; over={}
    for j,(p,p2,q,q2,s) in enumerate(cr):
        o,u=((p,p2),(q,q2)) if s else ((q,q2),(p,p2))
        under[(u[0],1)]=j; under[(u[1],0)]=j; over[j]=o
    comp=[None]*N; dr=[0]*N; paths=[]
    for s0 in range(N):
        if comp[s0] is not None: continue
        s,d=s0,1; path=[]
        while True:
            comp[s]=len(paths); dr[s]=d; e=(s,1 if d==1 else 0); path.append((s,e)); s2,e2=join[e]; s,d=s2,(1 if e2==0 else -1)
            if s==s0: break
        paths.append(path)
    # rotate so that each path starts right after an undercrossing, then number the arcs
    arc=[None]*N; na=0; acomp=[]; starts=[]
    for c,path in enumerate(paths):
        k=next((i for i,(s,e) in enumerate(path) if e in under),None)
        if k is not None: path=path[k+1:]+path[:k+1]
        paths[c]=path; acomp.append(c); starts.append(na); arc_now=na; na+=1
        for i,(s,e) in enumerate(path):
            arc[s]=arc_now
            if e in under and i<len(path)-1: arc_now=na; na+=1; acomp.append(c)
    res=[]
    for c,path in enumerate(paths):
        l=[]
        for i,(s,e) in enumerate(path):
            if e in under:
                j=under[e]; o=over[j][0]; assert arc[over[j][0]]==arc[over[j][1]]
                p,p2,q,q2,sg=cr[j]; sign=(1 if sg else -1)*dr[p]*dr[q]
                l.append((arc[s],arc[o],sign,arc[path[(i+1)%len(path)][0]]))
        res.append(l)
    return na,acomp,res,starts
FIVE={"BDwhitehead":"u0 u1 -0 -0 u1 +0 +2 n1 u1 -0 -2 n1 u2 u3 u3 -2 -4 n3 u3 +2 +4 n3 u4 u5 +1 +2 +0 +1 +1 +2 +0 +1 -3 -4 -2 -3 +1 +2 +0 +1 -3 -4 -2 -3 n5 n4 n3 n2 n1 n0",
"fuse3Wh10":"u0 u1 -0 -0 u1 +0 +2 n1 u1 -0 -2 n1 u2 u3 u3 -2 -4 n3 n1 u1 u3 +2 +4 n3 u4 u5 +1 +2 +0 +1 +1 +2 +0 +1 -3 -4 -2 -3 +1 +2 +0 +1 -3 -4 -2 -3 n5 n4 n3 n2 n1 n0",
"BDbor":"u0 u1 u1 +0 +2 n1 u1 -0 -2 n1 u2 u3 u3 +2 +4 n3 u3 -2 -4 n3 u4 u5 u5 -4 -6 n5 u5 +4 +6 n5 +1 +2 +0 +1 -3 -4 -2 -3 +1 +2 +0 +1 -3 -4 -2 -3 +1 +2 +0 +1 -3 -4 -2 -3 n5 n4 n3 n2 n1 n0",
"f294":"u0 u1 u2 u3 u4 u5 +1 +0 +2 +1 -3 -4 -2 -3 +1 +0 +2 +1 -3 -4 -2 -3 +1 +0 +2 +1 -3 -4 -2 -3 u1 +0 +2 n1 u1 -0 -2 n1 u3 +2 +4 n3 u3 -2 -4 n3 u5 +4 +6 n5 u5 -4 -6 n5 -3 -1 n5 n4 n3 n2 n1 n0",
"fuse3Bor46":"u0 u1 u1 +0 +2 n1 u1 -0 -2 n1 u2 u3 u3 +2 +4 n3 u3 -2 -4 n3 u4 u5 u5 -4 -6 n5 +0 -7 n3 u3 +7 -0 n9 u9 u5 +4 +6 n5 +1 +2 +0 n3 u3 +1 -3 -4 -2 -3 +1 +2 +0 +1 -3 -4 -2 -3 +1 +2 +0 +1 -3 -4 -2 -3 n5 n4 n3 n2 n1 n0"}
