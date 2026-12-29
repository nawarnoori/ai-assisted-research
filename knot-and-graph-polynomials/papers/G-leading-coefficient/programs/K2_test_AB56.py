# nu = 5 and 6 with large blocks (full twists on 5 to 8 strands), many with torsion; 6 to 8 strands. usage: seed seconds
import sys,re
src=open(__file__.replace('AB56','AB')).read()
src=src.replace("seed,secs,nmax=map(int,sys.argv[1:4])","seed,secs=map(int,sys.argv[1:3]);nmax=8")
src=src.replace("n=random.randint(3,nmax);w=[];f=random.random()","n=random.randint(6,nmax);w=[];f=random.random()\n    b=random.randint(max(5,n-2),n);o=random.randint(0,n-b);x=[o+i for i in range(1,b)]*(b if b%2==0 else 2*b);w=x if random.random()<.5 else inv(x)\n    if random.random()<.5:return n,w+[g for g in rw(n,2) for _ in range(random.randint(1,3))]")
src=src.replace("if q.nu==0 or q.nu>6","if q.nu not in(5,6)")
exec(src)
