"""Item 7: search for a violation of 6*2^j | c_j and (|Tors| odd) 3*4^j | c_j; c_j from Kauffman states. Usage: seed seconds"""
from R11_lib import *
import sys,time,collections
rng=random.Random(int(sys.argv[1]));T0=time.time();LIM=float(sys.argv[2])
g_all={};g_odd={};cnt=collections.Counter();mn={}
def conj(n,z,l): g=rand_word(rng,n,l);return g+z+inv(g)
S=lambda w,k:[g+(k if g>0 else -k) for g in w]
F2=[1,2]*6
known={(3,6):(3,[1,2]*6,2),(5,10):(5,[1,2,3,4]*10,4),(4,4):(4,[1,2,3]*4,2),(6,6):(6,[1,2,3,4,5]*6,4),(8,8):(8,list(range(1,8))*8,6),(7,14):(7,list(range(1,7))*14,6)}
for k,(n,w,nu) in known.items():
    try: V=jones([(n,w)])[0];print("T",k,"nu",Link(n,w).nu,"tors",Link(n,w).tors,"c_j",limit(V,nu//2))
    except RuntimeError as e: print("T",k,"overflow in 128 bits")
sys.stdout.flush()
while time.time()-T0<LIM:
    B=[]
    while len(B)<20:
        n=rng.choice((3,4,5,5,6,6,7));w=[]
        for _ in range(rng.randint(1,4)):
            z=rng.choice([F2,[1,2]*3,[1,1],[1]*4,[1,1,2,2],[1]]+([[1,2,3]*4,S(F2,1)] if n>=4 else [])+([S(F2,2),[1,2,3,4]*5] if n>=5 else [])+([S(F2,4)]*2 if n==7 else []))
            w+=conj(n,z if rng.random()<.5 else inv(z),rng.randint(0,3))
        if len(w)>80: continue
        l=Link(n,w)
        if l.nu in (2,4,6): B.append((n,w,l))
    for (n,w,l),V in zip(B,jones([(a,b) for a,b,_ in B])):
        nu=l.nu;j=nu//2;L=limit(V,j);c=abs(L[0]+L[1]);odd=l.tors%2;cnt[nu,"odd" if odd else "even"]+=1
        if c: cnt[nu,"odd" if odd else "even","nonzero"]+=1
        if c%(6*2**j) or (odd and c%(3*4**j)): print("VIOLATION",n,w,nu,l.tors,c)
        g_all[nu]=math.gcd(g_all.get(nu,0),c)
        if odd: g_odd[nu]=math.gcd(g_odd.get(nu,0),c)
        if c: mn[nu,odd]=min(mn.get((nu,odd),10**99),c)
print(dict(sorted(cnt.items(),key=str)));print("gcd all",g_all,"gcd odd Tors",g_odd,"smallest nonzero (nu,odd)",mn)
