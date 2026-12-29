# Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
# Build and run: see D22_run.sh and README.md of the folder code.
# Which values the proof of kappa_h(12) <= 233 needs. Own code; only the rule M(r,s) <= max(M(r-1,s), M(r,s-1), M(r-1,s-2)+M(r-2,s-3), 2M(r-1,s-3))
# (Corollary cor:sizes for b) and the listed values are used. s is the bound for the smaller class. M(r,s)=kappa_h(r) for s >= 2r-1.
# usage: python3 -I D22_bounds.py FOLDER     FOLDER is the main folder of the paper
from functools import lru_cache
F=[0,1]
while len(F)<20: F.append(F[-1]+F[-2])
def run(name, listed, kappa_known):
    used={}
    @lru_cache(None)
    def M(r,s):
        if s<0: return 0, 'none'
        if r<=1 : return 1,'rank at most 1'
        s=min(s,2*r-1)
        if (r,s) in listed: return listed[r,s],'list'
        o=[]
        if s==2*r-1 and r in kappa_known: o.append((kappa_known[r],'kappa'))
        if s<r: o.append((M(r-1,s)[0],'a graph of rank r has at least r vertices in each class'))
        elif s>=3:
            o.append(max((M(r-1,s)[0],'smaller rank'),(M(r,s-1)[0],'smaller class'),(M(r-1,s-2)[0]+M(r-2,s-3)[0],'case 1'),(2*M(r-1,s-3)[0],'case 2')))
        else: o.append((kappa_known[r],'kappa'))
        return min(o)
    def tree(r,s,seen,depth=0):
        s=min(s,2*r-1)
        if (r,s) in seen or r<=1 or s<0: return
        seen.add((r,s)); v,w=M(r,s); print('   '+'  '*depth+f'm_h({r},{s}) <= {v}   [{w}]')
        if w in('smaller rank','a graph of rank r has at least r vertices in each class'): tree(r-1,s,seen,depth+1)
        if w=='smaller class': tree(r,s-1,seen,depth+1)
        if w=='case 1': tree(r-1,s-2,seen,depth+1); tree(r-2,s-3,seen,depth+1)
        if w=='case 2': tree(r-1,s-3,seen,depth+1)
    print(name); 
    for q in [(9,16),(10,17),(10,18),(11,19),(11,20)]: print('  m_h%s <= %d [%s]'%(q,*M(*q)))
    print('  the derivation for m_h(11,19):'); tree(11,19,set())
K={r:F[r+1] for r in range(12)}
# values of the paper (Theorem thm:betti, computation): m_h(5,8), m_h(6,10), m_h(7,12), m_h(8,14), and the two lists for ranks 9 and 10
paper={(5,8):6,(6,10):10,(7,12):16,(8,14):26,(9,16):42,(10,18):68}
run('A. only the values printed in the paper', paper, K)
import sys,re
L={}   # (rank, size of the smaller class) -> largest b on the complete lists, program D11 (ranks 2 to 8) and betti9 (rank 9)
for l in open(sys.argv[1]+'/code/homology/D11_full_ranks2to7_and_8.txt'):
    if l.startswith('sizes'):
        t=l.split(); k=int(t[1]),int(t[2]); L[k]=max(L.get(k,0),int(t[t.index('largest_b')+1]))
nine={}
for l in open(sys.argv[1]+'/code/homology-ranks-9-10/rank9/merge.txt'):
    t=l.split()
    if len(t)==13 and t[0].isdigit(): nine[9,int(t[0])]=max(nine.get((9,int(t[0])),0),int(t[4]))
def table(L,ranks):      # m_h(r,s) is the largest of m_h(r-1,s) and the listed values with smaller class at most s (Lemma lem:list)
    o={}
    for r in ranks:
        for s in range(0,2*r): o[r,s]=max([o.get((r-1,min(s,2*r-3)),1)]+[v for (q,n),v in L.items() if q==r and n<=s])
    return o
eight=table(L,range(2,9)); print('m_h(r,s) from the complete lists:',{r:[eight[r,s] for s in range(r,2*r)] for r in range(5,9)})
B=dict(eight); B.update({(9,16):42,(10,18):68}); run('B. with the complete lists for ranks 2 to 8 and the two lists for (9,16) and (10,18)',B,K)
C=table({**L,**nine},range(2,10)); C[10,18]=68; run('C. with the complete list for rank 9 as well',C,K)
print('threshold: 2 m_h(11,20) <=',F[13],'<=> m_h(11,20) <=',F[13]//2,'; kappa_h(11)+kappa_h(10) =',F[12]+F[11])
