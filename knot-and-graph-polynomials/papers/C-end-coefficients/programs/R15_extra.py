# (1) random bipartite chord diagrams, every chord doubled: other end +-1, span = c-g, knot.  (2) refined bound of Theorem B on random links.
import random
from R15_bracket import *
from R15_zigzag import link,order,rank,f
random.seed(5)
def nc(m,L): # m disjoint chords on random distinct places of a line of L places
    for _ in range(9999):
        p=sorted(random.sample(range(L),2*m)); st=[];out=[]
        for i,x in enumerate(p):
            if st and (len(st)==2*m-i or random.random()<.5): out.append((st.pop(),x))
            else: st.append(x)
        if not st: return out
t=0;nz=0
while t<400:
    a,b=random.randint(1,4),random.randint(1,4); perm=nc(a,40); q=nc(b,40)
    A=[(3*x,3*y) for x,y in perm]; B=[(3*x+1,3*y+1) for x,y in q]; lines=A+B
    M=[sum(1<<j for j,(u,v) in enumerate(B) if (x<u<y<v) or (u<x<v<y)) for x,y in A]
    ends=[]
    for i,(x,y) in enumerate(lines):
        for c in (0,1): ends+= [(x+c/4,(i,c)),(y-c/4,(i,c))]
    ends.sort(); pos={}
    for p,(z,k) in enumerate(ends): pos.setdefault(k,[]).append(p)
    cr=order(link(pos,len(ends))); g=rank(M); fv=f(M,(1<<b)-1); br=bracket(cr); c=len(cr)
    assert comps(cr)==1 and br.get(c,0)==fv
    lo=-(c)-2*(c+2-2*g-1)+2; assert abs(br.get(lo,0))==1 and min(br)==lo
    if fv: assert (max(br)-min(br))//4==c-g; nz+=1
    t+=1
print('doubled diagrams',t,'with f != 0:',nz,': knot, other potential end +-1, span = c-g')
n=0;tight=0
for t in range(6000):
    k=random.randint(2,5); fr=[]
    for i in range(k):
        q=random.randint(2,7); p=random.choice([x for x in range(1,q) if __import__('math').gcd(x,q)==1]); fr.append(Fraction(p,q)*random.choice((1,1,1,-1)))
    if random.random()<.6: fr[0]=-abs(fr[0]); fr[1:]=[abs(x) for x in fr[1:]]
    cr=close(*montesinos(fr))
    if len(cr)>22: continue
    c,m,s,a,b=info(cr)
    if c-s==2:
        e=max(abs(a),abs(b)); n+=1; 
        assert e<=max(1,(c+m-3)//3),(fr,c,m,a,b); assert min(abs(a),abs(b))==1; tight+= e>1 and e==(c+m-3)//3
print('random Montesinos diagrams with c(D)-span=2:',n,'refined bound holds, attained with e>1 in',tight)
