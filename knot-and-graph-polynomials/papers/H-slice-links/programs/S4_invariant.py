"""Checks for the repaired part (c) of Proposition 6: F=(F1,F2)=odd coordinates of rho_{p_n}...rho_{p_1}(1,0,0).
(1) s_i F = F and linear parts, exactly; (2) F(A,C')=F(A',C) with the generating function of random 3-braids."""
import sys
def run(n_):
    sys.argv=['x',str(n_)]; g={}
    exec(open('S1_quandle.py').read().split("# (1) exact operators")[0],g); return g
for n in (2,3,4,5):
    g=run(n); v=(g['one'],{},{})
    for i in range(1,n+1): v=g['refl'](g['P'][i],v)
    inv=all(g['apply'](g['G'][i],z)==z for i in range(1,n) for z in v)
    lin=[{('A%d'%(k.bit_length()) if k<1<<n else 'C%d'%(k.bit_length()-n)):c for k,c in z.items() if bin(k).count('1')==1} for z in v[1:]]
    print('n',n,'F invariant under all s_i:',inv,'linear parts',lin,flush=True)
s=open('S1_generating.py').read()
s=s.replace("print('40 random","print('failures of F(A,C)=F(A,C) with primes, 40 random 3-braids:',badF)\nprint('40 random")
s=s.replace("    for typ,X in (('A',A),('C',C)):\n        for j in range(1,n+1):\n            p=X[j]",
"""    Ap={('A',j):add((1,A[j]),(1,der(G0,n+j-1,False))) for j in range(1,n+1)}; Ap.update({('C',j):C[j] for j in range(1,n+1)})
    for z in FF: badF+= apply(Cp,z)!=apply(Ap,z)
    for typ,X in (('A',A),('C',C)):
        for j in range(1,n+1):
            p=X[j]""")
s=s.replace("random.seed(3)","g3=run(3); v=(g3['one'],{},{})\nfor i in (1,2,3): v=g3['refl'](g3['P'][i],v)\nFF=v[1:]; badF=0\nrandom.seed(3)")
exec(s)
