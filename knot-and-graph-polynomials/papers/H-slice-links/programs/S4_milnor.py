"""First non-zero Milnor numbers (own code): longitudes in the Magnus expansion, all index sequences, linking numbers 0.
usage: S4_milnor.py name maxlength"""
import sys
sys.argv,av=['x','none'],sys.argv
exec(open('S4_links.py').read().split("if __name__")[0])
name,q=av[1],int(av[2]); D=q-1
for line in open('S2_refute.links'):
    f=line.split()
    if f[0]==name: break
X=diagram_events([(f[i],int(f[i+1])) for i in range(1,len(f),2)]); m,na,rel,lk,deg=structure(X)
def mul(a,b,d):
    by=defaultdict(list)
    for k,v in b.items(): by[len(k)].append((k,v))
    r={}
    for k,v in a.items():
        for l in range(d-len(k)+1):
            for k2,v2 in by[l]: z=k+k2; r[z]=r.get(z,0)+v*v2
    return {k:v for k,v in r.items() if v}
def inverse(a,d):
    N={k:-v for k,v in a.items() if k}; r={():1};p=r
    while True:
        p=mul(p,N,d)
        if not p: return r
        r=dict(r)
        for k,v in p.items(): r[k]=r.get(k,0)+v
# order the underpasses along each component: arcs are joined under -> next arc
nxt={}; where={}
for L,R,O,o,c,Rin in rel:
    a,b=(R,L) if Rin else (L,R)            # under strand comes in on arc a and leaves on arc b
    nxt[a]=(b,O,Rin); where[a]=c
base=[];cyc=[]
done=set()
for a in range(na):
    if a in done or a not in nxt: continue
    w=[a];b=nxt[a][0]
    while b!=a: w.append(b);b=nxt[b][0]
    done|=set(w);cyc.append((where[a],w))
assert len(cyc)==m and len(done)==na
gen={c:{():1,(c,):1} for c,_ in cyc}
val=[None]*na
for c,w in cyc:
    for a in w: val[a]={():1,(c,):1}
for d in range(1,D+2):       # after step d the arcs are right up to degree d, so the longitudes of step d are right up to degree d-1
    inv=[inverse(v,d) for v in val]; new=list(val); lon={}
    for c,w in cyc:
        g={():1};gi={():1}                   # x_{b} = g x_{w0} g^{-1}
        for a in w:
            b,O,Rin=nxt[a]                   # Rin: x_L = O x_R O^-1, else x_R = O^-1 x_L O
            h,hi=(val[O],inv[O]) if Rin else (inv[O],val[O])
            g=mul(h,g,d);gi=mul(gi,hi,d)
            if b!=w[0]: new[b]=mul(mul(g,gen[c],d),gi,d)
        lon[c]=g
    val=new
    best=[]
    for c,g in lon.items():
        e=g.get((c,),0)                      # self-writhe correction: multiply by x_c^{-e}
        cor=gen[c] if e<0 else inverse(gen[c],d)
        for _ in range(abs(e)): g=mul(g,cor,d)
        best+=[(k+(c,),v) for k,v in g.items() if len(k)==d-1 and k]
    if d>1: print(name,'length',d,'non-zero Milnor numbers:',len(best),best[:1],flush=True)
    if best: break
