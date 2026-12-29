import itertools
src=open(__file__.replace('U10_exchange','U10_checks')).read().split('def table')[0]; exec(src)
for p in (5,7):
    E=list(itertools.combinations(range(p),2)); a=vals2(lap(p,E))
    H=[e for e in E if e not in((0,1),(1,2),(0,2))]+[(0,p),(1,p),(2,p)]; b=vals2(lap(p+1,H))
    print('K_%d'%p,'invariant factors',a,'after one unweighted exchange of a triangle for a star',b)
