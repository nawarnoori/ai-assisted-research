# E_tangles.py in the same folder uses this: a Kauffman bracket program written by a referee without use of the other programs. How to run the programs: see README.md of the paper folder.
"""Kauffman bracket of a planar diagram code, written from scratch by referee E.
A crossing (a,b,c,d) lists its four arcs counterclockwise from an end of the lower strand;
it is A [a-b][c-d] + 1/A [a-d][b-c]. Polynomials are dictionaries power of A -> coefficient."""
def add(p,q,s,c=1):
    for e,v in q.items():
        v=p.get(e+s,0)+c*v
        if v: p[e+s]=v
        else: p.pop(e+s,None)
def bracket(pd,free=()):
    """bracket with the unknot equal to 1; free: number of extra closed circles is not needed"""
    left=list(range(len(pd))); state={frozenset():{0:1}}; opened=set()
    def join(m,x,y):
        """m: dictionary end->end of open arcs. Glue arc ends x and y (labels)."""
    while left:
        i=max(left,key=lambda j:len(opened&set(pd[j]))); left.remove(i); a,b,c,d=pd[i]
        new={}
        for st,poly in state.items():
            for s,pairs in((1,((a,b),(c,d))),(-1,((a,d),(b,c)))):
                m=dict(st); loops=0
                for x,y in pairs:
                    # strands x-y added; each label occurs twice in total
                    if x==y: loops+=1; continue
                    X=m.pop(x,None)
                    if X is not None and X!=x: m.pop(X)
                    # path from y to X (if x was open) else to x
                    if X is None: end=x
                    else: end=X
                    if end==y: loops+=1; continue
                    Y=m.pop(y,None)
                    if Y is not None: m.pop(Y); 
                    end2=y if Y is None else Y
                    m[end]=end2; m[end2]=end
                key=frozenset(m.items()); q=dict(poly)
                for _ in range(loops):
                    r={}; add(r,q,2,-1); add(r,q,-2,-1); q=r
                add(new.setdefault(key,{}),q,s)
        state=new
        for x in(a,b,c,d): opened^={x}
        if a==b or b==c or c==d or a==d: pass
    (k,p),=state.items(); assert not k
    # every loop counted delta; divide once by delta
    p=dict(p); q={}
    while p:
        e=max(p); c=p[e]; q[e-2]=-c; add(p,{e:c,e-4:c},0,-1)
    return q
def writhe_components(pd):
    where={}
    for i,x in enumerate(pd):
        for k in range(4): where.setdefault(x[k],[]).append((i,k))
    seen={}; comps=0
    for i in range(len(pd)):
        for k in(0,1):
            if (i,k) in seen or (i,k+2) in seen: continue
            comps+=1; pos=(i,k)
            while pos not in seen:
                seen[pos]=1; out=(pos[0],(pos[1]+2)%4); u,v=where[pd[out[0]][out[1]]]
                pos=v if u==out else u
    w=0
    for i in range(len(pd)):
        under=(i,0) in seen; over=(i,1) in seen          # entering at 0 / entering at 1
        w+= -1 if under==over else 1                     # ccw a,b,c,d: under a->c, over b->d is negative
    return w,comps
def jones(pd):
    w,c=writhe_components(pd); assert c==1
    out={}
    for e,v in bracket(pd).items():
        e-=3*w; assert e%4==0; out[-e//4]=(-v if w%2 else v)
    return out
