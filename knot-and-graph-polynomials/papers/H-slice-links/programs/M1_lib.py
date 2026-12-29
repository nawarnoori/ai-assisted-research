"""Two-component links in plat-like event form (u cup, n cap, + and - crossings; see T1_w), cut into string links.
strings(ev): all places where two neighbouring upward strands of different components can be cut open.
magnus(ev,cut,d): Magnus expansions of the two 0-framed longitudes of the string link, up to degree d.
conway(ev): not here; a3,a5 of the closure come from M1_conway."""
import sys
sys.path.insert(0,'.'); from S2_links import Link
def parse(l):
    t=l.split(); return t[0],[(t[i],int(t[i+1])) for i in range(1,len(t),2)]
def strings(ev,L=None):
    L=L or Link(ev); r=[]
    for e,lev in enumerate(L.levels):
        for i in range(len(lev)-1):
            a,b=lev[i],lev[i+1]
            if L.comp[a[0]]!=L.comp[b[0]] and all(L.dir[g]==1-x for g,x in (a,b)): r.append((e,i,a,b))
    return r
def mul(a,b,d):
    r={}
    for x,v in a.items():
        for y,w in b.items():
            if len(x)+len(y)<=d: r[x+y]=r.get(x+y,0)+v*w
    return {k:v for k,v in r.items() if v}
def inv(a,d):
    N={k:-v for k,v in a.items() if k}; r={'':1}; p={'':1}
    while True:
        p=mul(p,N,d)
        if not p: return r
        for k,v in p.items(): r[k]=r.get(k,0)+v
def magnus(ev,cut,d=5,L=None):
    L=L or Link(ev); _,_,A,B=cut
    out={}                                    # (seg,end) of the strands entering a crossing from below or above -> crossing data
    for k,(t,a,b,a2,b2) in enumerate(L.cr):
        oa=(t=='+'); out[a]=(k,oa,a2); out[a2]=(k,oa,a); out[b]=(k,not oa,b2); out[b2]=(k,not oa,b)
    arcs=[0,0]; val={}; walks=[]; w=[0,0]
    for c,(g,e) in enumerate((A,B)):          # strand c starts just above the cut
        cur=(g,e); arc=(c,0); val[cur]=arc; un=[]
        while True:
            if cur in out:
                k,ov,q=out[cur]
                if not ov: un.append(k); arc=(c,arc[1]+1)
            else: q=L.nxt[cur]
            nx=(q[0],1-q[1]); val[q]=arc
            if q[0]==g and nx==(g,e): break
            val[nx]=arc; cur=nx
        walks.append(un); arcs[c]=arc[1]+1
    over=[val[a if t=='+' else b] for t,a,b,_,_ in L.cr]
    for k,(t,a,b,a2,b2) in enumerate(L.cr): assert over[k]==val[a2 if t=='+' else b2]
    base=[{'':1,'1':1},{'':1,'2':1}]; M=[[base[c]]*arcs[c] for c in (0,1)]
    for it in range(d+2):
        I=[[inv(x,d) for x in m] for m in M]; new=[[base[c]] for c in (0,1)]; lon=[]
        for c in (0,1):
            l={'':1}; li={'':1}
            for k in walks[c]:
                o=over[k]; x,y=M[o[0]][o[1]],I[o[0]][o[1]]
                if L.sign[k]<0: x,y=y,x
                l=mul(l,x,d); li=mul(y,li,d); new[c].append(mul(li,mul(base[c],l,d),d))
            lon.append(l)
        if new==M: break
        M=new
    lk=L.lk()
    for c in (0,1):
        f=lk[L.comp[(A,B)[c][0]]][L.comp[(A,B)[c][0]]]; b=base[c] if f<0 else inv(base[c],d)
        for _ in range(abs(f)): lon[c]=mul(b,lon[c],d)   # on the left, so that the top meridian is still l^-1 x l
    return lon
