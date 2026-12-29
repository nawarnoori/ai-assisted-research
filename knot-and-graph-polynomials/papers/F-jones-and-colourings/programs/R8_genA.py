# Random closed braids with many invariant factors divisible by powers of 3 (test of Theorem A).
import random,sys
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def inv(w): return [(i,-m) for i,m in reversed(w)]
def fulltwist(a,k,e):   # e full twists on the k strands a..a+k-1
    w=[(i,1 if e>0 else -1) for _ in range(k) for i in (range(a,a+k-1) if e>0 else range(a+k-2,a-1,-1))]
    return w*abs(e)
def conj(n):
    return [(random.randrange(1,n),random.choice([-2,-1,1,2,1,-1])) for _ in range(random.randrange(0,5))]
cnt=0
while cnt<N:
    n=random.choice([5,7,7,9]); fam=random.randrange(4); w=[]
    if fam==0:      # conjugates of powers of one generator
        for _ in range(random.randrange(n-1,2*n)):
            g=conj(n); w+=g+[(random.randrange(1,n),random.choice([-1,1])*random.choice([3,6,9,9,18,27,27,81,162,243]))]+inv(g)
    elif fam==1:    # full twists on odd or even numbers of strands, plus powers: cables and torus links
        for _ in range(random.randrange(1,4)):
            k=random.randrange(3,min(n,7)+1); a=random.randrange(1,n-k+2); g=conj(n)
            w+=g+fulltwist(a,k,random.choice([-2,2,3,6,-3] if k<6 else [2,-2]))+inv(g)
        for i in range(1,n): w.append((i,random.choice([-1,1])*random.choice([0,3,9,27,81,9,27])))
    elif fam==2:    # double full twists on 3 and 5 strands and powers
        for _ in range(random.randrange(1,5)):
            k=random.choice([3,3,5]); a=random.randrange(1,n-k+2); g=conj(n)
            w+=g+fulltwist(a,k,random.choice([-2,2]))+inv(g)
        for _ in range(n-1):
            g=conj(n); w+=g+[(random.randrange(1,n),random.choice([-1,1])*random.choice([3,9,9,27,27,81,45]))]+inv(g)
    else:           # plus some letters that lower d_3
        for _ in range(random.randrange(n-1,2*n)):
            g=conj(n); w+=g+[(random.randrange(1,n),random.choice([-1,1])*random.choice([3,9,27,81]))]+inv(g)
        for _ in range(random.randrange(1,3)): w.append((random.randrange(1,n),random.choice([1,-1,2])))
    w=[x for x in w if x[1]!=0]
    if len(w)>150: continue
    print(f"A{cnt}_f{fam}",n,*[f"{i}:{m}" for i,m in w]); cnt+=1
