# plats of 5 and 6 bridges with few crossings and d=4, many with rho=-1: products of conjugates of the 20-crossing Chen word and of cubes; rho and d from M18_eval (plat side)
import random,subprocess,sys
random.seed(int(sys.argv[1])); cnt=int(sys.argv[2]); ev=sys.argv[3]
chen=[-1,2,3,-4,3]*4
def rw(n,k): return [random.choice([1,-1])*random.randint(1,n-1) for _ in range(k)]
inv=lambda w:[-a for a in reversed(w)]
def red(w):
    r=[]
    for l in w:
        if r and r[-1]==-l: r.pop()
        else: r.append(l)
    return r
seen={'0':0,'2':0}; got=0
while got<cnt:
    m=random.choice([5,5,6]); n=2*m; w=[]
    for _ in range(random.choice([1,1,2])):
        s=random.randint(0,n-5); g=rw(n,random.randint(2,7)); c=[a+s if a>0 else a-s for a in chen]; w+=g+(c if random.random()<.5 else inv(c))+inv(g)
    for _ in range(random.randint(0,2)): g=rw(n,random.randint(0,4)); w+=g+[random.choice([1,-1])*random.randint(1,n-1)]*3+inv(g)
    if m==6: w+=rw(n,random.randint(1,3))          # 6 bridges: d=5 unless changed
    w=red(w)
    if len(w)>60: continue
    o=subprocess.run([ev],input='plat %d %s\n'%(m,' '.join(map(str,reversed(w)))),capture_output=True,text=True).stdout.split()
    if o[6]!='4' or seen.get(o[7],0)>=(cnt+1)//2: continue
    seen[o[7]]=seen.get(o[7],0)+1; got+=1; u=' '.join(str(i^1) for i in range(n))
    print('plat',m,4,{'0':0,'2':-1}.get(o[7],o[7]),'Q',u,'u',u,'w',*w)
