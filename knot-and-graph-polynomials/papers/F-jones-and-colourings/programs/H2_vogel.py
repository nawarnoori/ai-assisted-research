# own Vogel algorithm: plats (lines "family m d rho Q .. u .. w word", letters +-i, 100+i = turn-back, LAST letter first) -> closed braids "family-braid n d rho w word"
# usage: H2_vogel.py maxlength ; the closed braid may be the mirror image, which changes neither rho nor lambda^2
import sys,random
def red(w):
    r=[]
    for l in w:
        if r and r[-1]==-l and abs(l)<100: r.pop()
        else: r.append(l)
    return r
def darts(Q,u,w):
    # corners counterclockwise BL,BR,TR,TL = 0..3; over axis 0 (corners 0,2) or 1 (corners 1,3)
    n=len(Q); link={}; over=[]; free=0
    # every strand end is a node; plain chaining through dict of partners
    cur=[None]*n; arcs={}; cnt=[0]
    def node(): cnt[0]+=1; return ('n',cnt[0])
    def join(a,b): arcs.setdefault(a,[]).append(b); arcs.setdefault(b,[]).append(a)
    for i in range(n):
        if u[i]>i: a,b=node(),node(); join(a,b); cur[i],cur[u[i]]=a,b
    for l in reversed(w):
        i=abs(l)%100-1
        if abs(l)>=100: join(cur[i],cur[i+1]); a,b=node(),node(); join(a,b); cur[i],cur[i+1]=a,b; continue
        k=len(over); over.append(0 if l>0 else 1); join(cur[i],(k,0)); join(cur[i+1],(k,1)); cur[i],cur[i+1]=node(),node(); join(cur[i],(k,3)); join(cur[i+1],(k,2))
    for i in range(n):
        if Q[i]>i: join(cur[i],cur[Q[i]])
    opp={}; seen=set()
    for k in range(len(over)):
        for j in range(4):
            p=(k,j); q=arcs[p][0]
            while q[0]=='n':
                seen.add(q); x=arcs[q]; p,q=q,(x[1] if x[0]==p else x[0]) if x[0]!=x[1] else x[0]
            opp[(k,j)]=q
    for a in arcs:
        if a[0]=='n' and a not in seen:
            free+=1; st=[a]; seen.add(a)
            while st:
                for b in arcs[st.pop()]:
                    if b not in seen: seen.add(b); st.append(b)
    return opp,over,free
def braid(opp,over):
    N=len(over); into={}
    for k in range(N):
        for j in range(4):
            a=(k,j)
            while a not in into: into[a]=True; o=(a[0],(a[1]+2)%4); into[o]=False; a=opp[o]
    while True:
        N=len(over); nxt={}                       # Seifert smoothing: incoming corner -> outgoing corner
        for k in range(N):
            a=next(j for j in range(4) if into[(k,j)] and into[(k,(j+1)%4)]); nxt[(k,a)]=(k,(a+3)%4); nxt[(k,(a+1)%4)]=(k,(a+2)%4)
        circ={}; c=0
        for d in nxt:
            if d in circ: continue
            while d not in circ: circ[d]=c; o=nxt[d]; circ[o]=c; d=opp[o]
            c+=1
        face={}; mv=None; faces=[]
        for d in opp:
            if d in face: continue
            F=[]
            while d not in face: face[d]=len(faces); F.append(d); e=opp[d]; d=(e[0],(e[1]+3)%4)
            faces.append(F)
            for side in (False,True):
                L=[x for x in F if into[x]==side]
                for x in L[1:]:
                    if circ[x]!=circ[L[0]]: mv=(L[0],x,side); break
                if mv: break
            if mv: break
        if not mv: break
        x,y,side=mv                              # side False: oriented edges with the face on the left
        p,q=(x,opp[x]) if not side else (opp[x],x); r,s=(y,opp[y]) if not side else (opp[y],y)
        X,Y=N,N+1; over+= [0,0]; E,W=(1,3) if not side else (3,1)
        for a,b in ((p,(X,0)),((X,2),(Y,2)),((Y,0),q),(r,(Y,E)),((Y,W),(X,E)),((X,W),s)): opp[a]=b; opp[b]=a
        for d in ((X,0),(X,E),(Y,2),(Y,E)): into[d]=True
        for d in ((X,2),(X,W),(Y,0),(Y,W)): into[d]=False
    for d in opp:                                 # complete the faces
        if d in face: continue
        F=[]
        while d not in face: face[d]=len(faces); F.append(d); e=opp[d]; d=(e[0],(e[1]+3)%4)
        faces.append(F)
    right={}; sg={}
    for k in range(len(over)):
        a=next(j for j in range(4) if into[(k,j)] and into[(k,(j+1)%4)]); l,r=circ[(k,a)],circ[(k,(a+1)%4)]; assert right.setdefault(l,r)==r; sg[k]=(l,1 if over[k]==a%2 else -1)
    start=set(range(c))-set(right.values()); assert len(start)==1; o=[start.pop()]
    while o[-1] in right: o.append(right[o[-1]])
    assert len(o)==c; pos={x:i for i,x in enumerate(o)}
    e=next(d for d in opp if not into[d] and circ[d]==o[0]); first=[e]
    for z in o[1:]:
        f=face[opp[first[-1]]]                   # face on the right of the last edge
        first.append(next(d for d in faces[f] if not into[d] and circ[d]==z))
    seqs=[]
    for e in first:
        S=[]; d=opp[e]
        while True:
            S.append(d[0]); t=nxt[d]
            if t==e: break
            d=opp[t]
        seqs.append(S)
    ptr=[0]*c; w=[]; tot=len(over)
    while len(w)<tot:
        for i in range(c-1):
            while ptr[i]<len(seqs[i]) and ptr[i+1]<len(seqs[i+1]) and seqs[i][ptr[i]]==seqs[i+1][ptr[i+1]]:
                k=seqs[i][ptr[i]]; assert pos[sg[k][0]]==i; w.append(sg[k][1]*(i+1)); ptr[i]+=1; ptr[i+1]+=1; break
            else: continue
            break
        else: raise AssertionError('no order')
    return c,w[::-1]
def comps(opp,over):
    seen=set(); out=[]
    for k in range(len(over)):
        if k in seen: continue
        st=[k]; seen.add(k); C=[k]
        while st:
            z=st.pop()
            for j in range(4):
                y=opp[(z,j)][0]
                if y not in seen: seen.add(y); st.append(y); C.append(y)
        ix={z:i for i,z in enumerate(C)}; out.append(({(ix[z],j):(ix[opp[(z,j)][0]],opp[(z,j)][1]) for z in C for j in range(4)},[over[z] for z in C]))
    return out
if __name__=='__main__':
    lim=int(sys.argv[1])
    for line in sys.stdin:
        f=line.split()
        if len(f)<6 or 'Q' not in f: continue
        iq,iu,iw=f.index('Q'),f.index('u'),f.index('w'); Q=list(map(int,f[iq+1:iu])); u=list(map(int,f[iu+1:iw])); w=red(list(map(int,f[iw+1:])))
        if len(w)>lim: continue
        opp,over,free=darts(Q,u,w); n=0; W=[]
        for o,v in comps(opp,over): c,b=braid(o,v); W+=[x+n if x>0 else x-n for x in b]; n+=c
        print(f[0]+'-braid',n+free,f[2],f[3],'w',*W,flush=True)
