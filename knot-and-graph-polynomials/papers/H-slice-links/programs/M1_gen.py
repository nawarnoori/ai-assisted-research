"""Random links with two components: closed braids (br), plats (pl). argv: kind count seed maxcrossings. Linking number printed in the tag."""
import sys,random
sys.path.insert(0,'.'); from S2_links import Link,braid,plat
kind,N,seed,mx=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); rnd=random.Random(seed); k=0
while k<N:
    if kind=='br': n=rnd.choice([4,5,6]); ev=braid(n,[rnd.choice((1,-1))*rnd.randint(1,n-1) for _ in range(rnd.randint(10,mx))])
    else: n=rnd.choice([3,3,4]); ev=plat(n,[rnd.choice((1,-1))*rnd.randint(1,2*n-1) for _ in range(rnd.randint(10,mx))])
    L=Link(ev)
    if L.mu!=2: continue
    lk=L.lk()[0][1]
    if lk and (kind=='br' or rnd.random()<.9): continue
    print('%s%d_%d:%d'%(kind,seed,k,lk),*['%s %d'%e for e in ev]); k+=1
