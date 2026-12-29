# Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
# Build and run: see D22_run.sh and README.md of the folder code.
# Keeps the trees which the test tree_possible() of program C keeps (at most 3R - m points with one or two tree edges); prints how many of
# these also have a leaf joined to a point with exactly two tree edges. usage: D22_prefilter.py R FILE > OUT
import sys
from collections import Counter
R=int(sys.argv[1]); f=open(sys.argv[2]); n=int(f.readline()); out=[]; bad=0; hist=Counter()
for l in f:
    t=list(map(int,l.split())); d=Counter(t); m=len(t)//2
    k=sum(x<=2 for x in d.values())
    if k>3*R-m: continue
    out.append(l); hist[k]+=1
    bad+=any(min(d[t[2*i]],d[t[2*i+1]])==1 and max(d[t[2*i]],d[t[2*i+1]])==2 for i in range(m))
print(len(out)); sys.stdout.writelines(out); print(n,'trees',len(out),'kept',bad,'with a leaf at a point with two edges; points with one or two edges:',dict(hist),file=sys.stderr)
