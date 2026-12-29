import re,sys
paper={}
for l in open('release/papers/C-end-coefficients/code/kappa-direct/results/all_sizes.txt'):
    p=l.split()
    if p[0]=='sizes': paper[tuple(map(int,p[1:4]))]=(int(p[4]),int(p[5]))
D='check-outputs/paper-C-referee-2026-12-27/'
for fn in sys.argv[1:]:
    same=diff=0; tot=0; mx=0; rs=set()
    for l in open(D+fn):
        m=re.match(r'r=(\d+) n=(\d+).*?sets,max\)=\[(.*)\] t=',l)
        if not m: continue
        r,n=int(m[1]),int(m[2]); rs.add(r)
        for k,c,v in re.findall(r'\((\d+), \((\d+), (\d+)\)\)',m[3]):
            tot+=int(c); mx=max(mx,int(v)); 
            if paper.get((r,n,int(k)))==(int(c),int(v)): same+=1
            else: diff+=1; print('DIFF',r,n,k,c,v,paper.get((r,n,int(k))))
    print(fn,'ranks',rs,'size pairs equal',same,'different',diff,'sets',tot,'max',mx, 'pairs in the paper for the last rank',sum(1 for x in paper if x[0]==max(rs)))
