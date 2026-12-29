"""Compares the closed braid of Lemma 21.1 with the two knots 18nh_00594480 and 18nh_00594481 of Burton's table."""
import regina, snappy, itertools
sigs={"80":"sabcdbefcdghaijklmhgnofeipqrklmnojpqrllRsTsF+-N--","81":"sabcdbefcdghigjklmnopjfeklqrhiaqmnoprlRQYmlF+-N--"}
w=[1,2,3,-4,3,-5,4,-3,-6,5,4,3,3,-2,-1,3,-4,-3,-5,-4,3,3,2,3,3,3,3,2,6,5,4,3,3,2]
M={}
for k,s in sigs.items():
    L=regina.Link.fromKnotSig(s)
    print(k,"crossings",L.size(),"components",L.countComponents(),"Jones",L.jones())
    M[k]=snappy.Link([tuple(c) for c in L.pdData()]).exterior()
B=snappy.Link(braid_closure=w); print("braid components",len(B.link_components)); M["braid"]=B.exterior()
for k,m in M.items():
    r=m.canonical_retriangulation()
    print(k,m.volume(),m.solution_type(),"H1",m.homology(),"canonical cells retriangulated into",r.num_tetrahedra(),"tetrahedra")
    M[k]=(m,m.isometry_signature())
for a,b in itertools.combinations(M,2): print(a,b,"same isometry signature:",M[a][1]==M[b][1],"| is_isometric_to:",end=" ");\
    print(M[a][0].is_isometric_to(M[b][0]) if M[a][1]==M[b][1] else "not asked")
