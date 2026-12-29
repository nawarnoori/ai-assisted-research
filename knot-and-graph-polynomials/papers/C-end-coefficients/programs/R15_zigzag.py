from R15_bracket import *
def T(seq):
    seq=list(seq); m=len(seq); out=set()
    for k in range(m-2):
        rest=sorted(seq[k:]); i=rest.index(seq[k]); L=len(rest)
        for q in (rest[(i-1)%L],rest[(i+1)%L]): out.add(tuple(sorted((seq[k],q))))
    out.add(tuple(sorted(seq[-2:]))); return sorted(out)
def gam(m): # points doubled: integer j -> 2j, half-integers odd, mod 2m
    P=[0];Q=[]
    j=1
    while len(P)<m: P+=[-j,j][:m-len(P)]; j+=1
    j=0
    while len(Q)<m: Q+=[-j-Fraction(1,2),j+Fraction(1,2)][:m-len(Q)]; j+=1
    return T([int(2*x)%(2*m) for x in P]),T([int(2*x)%(2*m) for x in Q])
def cross(a,b): return a[0]<b[0]<a[1]<b[1] or b[0]<a[0]<b[1]<a[1]
def rank(rows):
    b=[]
    for v in rows:
        for x in b: v=min(v,v^x)
        if v:b.append(v)
    return len(b)
def f(rows,all_):
    if not rows: return 1 if all_==0 else 0
    r=min(rows,key=lambda x:bin(x).count('1'))
    if r==0: return 0
    y=r&-r
    return f([x&~y for x in rows],all_&~y)-f([x for x in rows if not x&y],all_&~y)
def chord_diagram(lines,mult): # resolve common ends: lines of the same polygon stay disjoint
    ends=[]
    N=1000
    for i,(a,b) in enumerate(lines):
        for c in range(mult):
            # at corner a order ends so that same-polygon lines do not cross: farther other end comes first going round
            ends.append((a,-((b-a)%N) if mult==1 else -((b-a)%N)+ c/10,(i,c),0)); ends.append((b,-((a-b)%N) - c/10,(i,c),1))
    ends.sort(key=lambda t:(t[0],t[1]))
    pos={}
    for p,t in enumerate(ends): pos.setdefault(t[2],[]).append(p)
    return pos,len(ends)
def link(pos,L):
    cr=[]
    for k,(p,q) in pos.items():
        pm,pp,qm,qp=(p-1)%L,p,(q-1)%L,q
        cr.append(((pm,qp,qm,pp),'z'))
    return cr
def order(cr):
    # greedy small frontier
    left=list(cr); out=[]; op=set()
    while left:
        best=min(left,key=lambda c:len(op^set(c[0])) )
        left.remove(best); out.append(best); op^=set(best[0])
    return out
fib=[0,1]
while len(fib)<60: fib.append(fib[-1]+fib[-2])
if __name__=='__main__':
    for m in range(2,16):
        P,Q=gam(m); M=[sum(1<<j for j,q in enumerate(Q) if cross(p,q)) for p in P]
        # reducedness
        cols=[sum(1<<i for i in range(len(P)) if M[i]>>j&1) for j in range(len(Q))]
        red=all(not(a&b==a) for S in (M,cols) for i,a in enumerate(S) for j,b in enumerate(S) if i!=j)
        v=f(M,(1<<len(Q))-1) 
        print('m',m,'sizes',len(P),len(Q),'rank',rank(M),'f',v,'expected',(-1)**(m-1)*fib[m],'reduced',red)
        assert v==(-1)**(m-1)*fib[m] and rank(M)==m-1 and red
    for mult,ms in ((1,range(2,8)),(2,range(2,7))):
      for m in ms:
        P,Q=gam(m); pos,L=chord_diagram(P+Q,mult); cr=link(pos,L)
        # check interlacement is that of the lines
        ks=list(pos); lines=P+Q
        for a in ks:
            for b in ks:
                if a<b: assert cross(pos[a],pos[b])==(cross(lines[a[0]],lines[b[0]]) if a[0]!=b[0] else False),(m,a,b)
        c=len(cr); o=order(cr); b=bracket(o); top=b.get(c,0); lo=min(b); 
        print('mult',mult,'m',m,'g',m-1,'crossings',c,'components',comps(cr),'coefficient of A^c (potential end)',top,'max degree is c:',max(b)==c,'other end',b[lo],'span V',(max(b)-lo)//4,'c-g',c-(m-1),flush=True)
