# Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
# Build and run: see README.md of the folder code.
"""Bounds F1 = M(R-2;a-3,b-3) and F2 = M(R-1;a-2,b-2) from the table of complete lists up to rank 9. usage: W_bounds.py R a b"""
import sys
T={}
for l in open('Q2_largest_by_sizes_to9.txt'):
    r,x,y,f=map(int,l.split()); T[r,x,y]=f
def M(r,p,q): return max([1]+[f for (k,x,y),f in T.items() if k<=r and ((x<=p and y<=q) or (y<=p and x<=q))])
R,a,b=map(int,sys.argv[1:4]); print(M(R-2,a-3,b-3),M(R-1,a-2,b-2))
