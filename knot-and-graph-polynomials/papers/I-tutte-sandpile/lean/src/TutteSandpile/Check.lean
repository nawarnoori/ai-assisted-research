import TutteSandpile.Examples

/-!
# Check of the main statements

For every main statement this file prints the statement and the axioms that its proof uses.
-/

#print TutteSandpile.conn
#print TutteSandpile.comps
#print TutteSandpile.N
#print TutteSandpile.lap
#print TutteSandpile.redLap
#print TutteSandpile.IsRootSet
#print TutteSandpile.Sandpile
#print TutteSandpile.Adm
#print TutteSandpile.markSum
#print TutteSandpile.markSup
#print TutteSandpile.markCoef
#print TutteSandpile.KEdge
#print TutteSandpile.Kends
#print TutteSandpile.Yends
#print TutteSandpile.countAux
#print TutteSandpile.countConn
#check @TutteSandpile.N_eq_markSum
#print axioms TutteSandpile.N_eq_markSum
#check @TutteSandpile.matrix_tree
#print axioms TutteSandpile.matrix_tree
#check @TutteSandpile.forest_theorem
#print axioms TutteSandpile.forest_theorem
#check @TutteSandpile.prod_dvd_N
#print axioms TutteSandpile.prod_dvd_N
#check @TutteSandpile.pow_dvd_N
#print axioms TutteSandpile.pow_dvd_N
#check @TutteSandpile.exists_isRootSet
#print axioms TutteSandpile.exists_isRootSet
#check @TutteSandpile.isRootSet_singleton
#print axioms TutteSandpile.isRootSet_singleton
#check @TutteSandpile.lap_eq_lapMatrix
#print axioms TutteSandpile.lap_eq_lapMatrix
#check @TutteSandpile.nullity_zero_iff_isAcyclic
#print axioms TutteSandpile.nullity_zero_iff_isAcyclic
#check @TutteSandpile.comps_eq_card
#print axioms TutteSandpile.comps_eq_card
#check @TutteSandpile.forest_theorem_simple
#print axioms TutteSandpile.forest_theorem_simple
#check @TutteSandpile.fittingIdeal_zmod
#print axioms TutteSandpile.fittingIdeal_zmod
#check @TutteSandpile.sandpile_complete
#print axioms TutteSandpile.sandpile_complete
#check @TutteSandpile.N_zero_one_modEq
#print axioms TutteSandpile.N_zero_one_modEq
#check @TutteSandpile.complete_not_mem
#print axioms TutteSandpile.complete_not_mem
#check @TutteSandpile.complete_c1
#print axioms TutteSandpile.complete_c1
#check @TutteSandpile.countConn_eq
#print axioms TutteSandpile.countConn_eq
#check @TutteSandpile.N_eq_countConn
#print axioms TutteSandpile.N_eq_countConn
#check @TutteSandpile.N_K5
#print axioms TutteSandpile.N_K5
#check @TutteSandpile.sandpile_K5
#print axioms TutteSandpile.sandpile_K5
#check @TutteSandpile.K5_fails
#print axioms TutteSandpile.K5_fails
#check @TutteSandpile.N_Y
#print axioms TutteSandpile.N_Y
#check @TutteSandpile.sandpile_Y
#print axioms TutteSandpile.sandpile_Y
#check @TutteSandpile.Y_fails
#print axioms TutteSandpile.Y_fails
#check @TutteSandpile.fittingIdeal_eq_minors
#print axioms TutteSandpile.fittingIdeal_eq_minors
#check @TutteSandpile.dvd_N_of_dvd_minors
#print axioms TutteSandpile.dvd_N_of_dvd_minors
