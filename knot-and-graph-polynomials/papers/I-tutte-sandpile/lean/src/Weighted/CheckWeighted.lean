import Weighted.Main

/-!
# The main statements and the axioms they use
-/

open Weighted

-- Lemma 8.1
#print axioms hop_mul_self
#print axioms hop_mul_hop_succ
#print axioms hop_mul_hop_pred
#print axioms hop_mul_hop_comm
#print axioms toLin_hop
-- Lemma 8.2
#print axioms even_curves
#print axioms tr_turnOp
#print axioms lemma_trace
-- Lemma 8.3
#print axioms lemma_factor
#print axioms one_add_smul_hop
-- Lemma 8.4
#print axioms coeff_tr_mem
-- The state sum of a weighted closed braid
#print axioms stateSum_eq_tr
#print axioms fittingIdeal_coker
#print axioms coeff_stateSum_mem_fittingIdeal
-- Lemma 9.3
#print axioms coker_redM_equiv
#print axioms fitting_sandpile_eq
-- Formula (27) and Lemma 9.2
#print axioms curves_eq_corank_add_nullity
#print axioms card_vert
#print axioms comps_univ
#print axioms corank_nullity_spec
#print axioms exponent_eq
#print axioms stateSum_eq_Fsum
-- Proposition 7.1 for the graphs of closed braids
#print axioms coeff_Fsum_mem_fittingIdeal

/-- Test: two strands with two crossings. If the inner gap is shaded, the graph has two vertices. -/
example : Fintype.card (Vert (fun _ : Fin 2 => (0 : Fin 1)) true) = 2 := by
  rw [card_vert _ (fun p => ⟨0, Subsingleton.elim _ _⟩)]; decide

/-- Test: if the two outer gaps are shaded, the graph has two vertices and two parallel edges. -/
example : Fintype.card (Vert (fun _ : Fin 2 => (0 : Fin 1)) false) = 2 := by
  rw [card_vert _ (fun p => ⟨0, Subsingleton.elim _ _⟩)]; decide

/-- Test: three strands with the word `1 2 1 2` and shaded gaps `1` and `3`: three vertices. -/
example : Fintype.card (Vert (fun m : Fin 4 => (⟨m % 2, by omega⟩ : Fin 2)) true) = 3 := by
  rw [card_vert _ (by decide)]; decide
