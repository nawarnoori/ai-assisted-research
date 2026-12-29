# The rest of Question 25.3 (2j > d = d_3(H)): least v_3(c_j) over links with the group H and allowed a
# should be 1 for d/2 < j < f(d) and 0 for j >= f(d). Links: A'-type links for the largest invariant factors.
import sys
src=open(__file__.replace('R8_Q253','R8_AB')).read().split("if mode=='Ap':")[0]
sys.argv=[sys.argv[0],'Q',sys.argv[1],sys.argv[2],sys.argv[3]]; exec(src)
f=lambda d:min(d,(d+1)//2+2)
W={j:base(j) for j in (1,2,3,4)}
def times(c):
    return [(-c[a]+(c[a-1] if a else 0))%M for a in range(T)]
jobs=[]
while len(jobs)<N:
    r=random.randrange(1,10); h=group(r,[3],12); d=sum(vv(x,3)>=1 for x in h)
    if d==0 or (d>=8 and random.random()<.0): continue
    if r+1>10: continue
    # kind 'sum': connected sum of T(2,h_i); kind 'ring': even part d' = 2*(d//2) carried by a link of Theorem A'
    g=d//2; L=[('sum',conn(1,[],[h_ for h_ in h]))]
    if g>=1:
        s=r-2*g
        for sg in range(4):
            w=list(W[g])+[(i+1,h[s+i]*(-1 if (sg&1 and i==0) else 1)) for i in range(2*g)]
            ms=list(h[:s]); 
            if sg&2 and ms: ms[-1]=-ms[-1]
            L.append(('ring',conn(2*g+1,w,ms)))
    jobs.append((h,d,L))
flat=[x[1] for q in jobs for x in q[2]]; R=ev(flat); pos=0
for h,d,L in jobs:
    res={}
    for kind,_ in L:
        c,H=R[pos]; pos+=1
        if H[3]!=[vv(x,3) for x in h]: fail('H',h)
        z=list(c)
        for i in range(T):
            for j in range(d//2+1,T): res[j]=min(res.get(j,INF),v(z[j],3))
            z=times(z)
    for j in res:
        want=1 if j<f(d) else 0; st[f'd={d}: pairs (group,j)']+=1
        if res[j]<want: fail('below bound',h,d,j,res[j])
        if res[j]>want: st[f'NOT ATTAINED d={d} j={j}']+=1
print('groups',len(jobs),'failures',bad)
for k in sorted(st): print(' ',k,st[k])
