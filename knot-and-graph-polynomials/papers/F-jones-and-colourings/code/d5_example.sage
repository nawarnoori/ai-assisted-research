# Run in SageMath 10.10: sage d5_example.sage.  The link with d=5 and symbol (1,-1,0): closure on six strands of ch*s5*ch*s5^-1, ch=(s1^-1 s2 s3 s4^-1 s3)^4.
P.<x>=PolynomialRing(ZZ); ch=[-1,2,3,-4,3]*4
for name,w in (('Chen link (as a braid on six strands SageMath drops the free strand)',ch+[5,-5]),('ch*s5*ch*s5^-1',ch+[5]+ch+[-5])):
    L=Link(BraidGroup(6)(w)); K=L.jones_polynomial(skein_normalization=True); e=[int(z) for z in K.exponents()]; lo=min(e)
    p=sum(ZZ(c)*(x-1)^((z-lo)//4) for z,c in zip(e,K.coefficients())); co=[p[j] for j in range(7)]
    S=L.seifert_matrix(); S=(S+S.transpose()).change_ring(GF(3))
    print(name,'crossings',len(L.pd_code()),'components',L.number_of_components(),'d',S.nrows()-S.rank(),'c_0..c_6',co,'c_5, c_3/3, c_1/9 mod 3:',co[5]%3,(co[3]/3)%3,(co[1]/9)%3, 'V',L.jones_polynomial())
