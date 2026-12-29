import JonesFitting.ExamplesB
import JonesFitting.Common

/-!
# Theorems A and B with nothing assumed, and the axioms of the main statements
-/

open Matrix Finset TauCeti Module

namespace JonesFitting

variable {n : ℕ}

/-- **Theorem A for every closed braid with even nullity `2 j`**, with the homology group of LEAN1 and
with nothing assumed: the expansion and the bases exist, and the formula holds for all of them. -/
theorem main_theoremA (w : BraidWord (n + 1)) {j : ℕ} (hr : finrank ℤ (homologyModel w) = 2 * j) :
    (∃ m c, IsExpansion w.closure.jonesPolynomial m c) ∧
    Nonempty (Basis (Fin (2 * j)) ℤ (leftKer (redMat w))) ∧
    Nonempty (Basis (Fin (2 * j)) ℤ (rightKer (redMat w))) ∧
    ∀ (κ : Basis (Fin (2 * j)) ℤ (leftKer (redMat w)))
      (y : Basis (Fin (2 * j)) ℤ (rightKer (redMat w))) (m : ℤ) (c : Polynomial ℤ),
      IsExpansion w.closure.jonesPolynomial m c → (∀ i < j, c.coeff i = 0) ∧
      ∃ ε : ℤˣ, (j.factorial : ℤ) * c.coeff j =
        ε * (Nat.card (Submodule.torsion ℤ (homologyModel w)) : ℤ) *
          Top (ext0 fun i => (κ i : Fin n → ℤ)) (ext0 fun i => (y i : Fin n → ℤ)) (tensorQ w ^ j) :=
  ⟨exists_isExpansion w, (exists_bases w (homologyModelEquiv w) hr).1,
    (exists_bases w (homologyModelEquiv w) hr).2,
    fun κ y m c hV => theoremA w (homologyModelEquiv w) κ y m c hV⟩

/-- **Theorem A for nullity 2 with one common basis**, for every closed braid with an odd number of
strands and with nothing assumed: `c_1 = ± |Tors| · Q(k_1, k_2; k_1, k_2)`. -/
theorem main_theoremA_common (hn : Even n) (w : BraidWord (n + 1))
    (hr : finrank ℤ (homologyModel w) = 2) :
    (∃ m c, IsExpansion w.closure.jonesPolynomial m c) ∧
    Nonempty (Basis (Fin 2) ℤ (colourings w)) ∧
    ∀ (k : Basis (Fin 2) ℤ (colourings w)) (m : ℤ) (c : Polynomial ℤ),
      IsExpansion w.closure.jonesPolynomial m c → c.coeff 0 = 0 ∧
      ∃ ε : ℤˣ, c.coeff 1 = ε * (Nat.card (Submodule.torsion ℤ (homologyModel w)) : ℤ) *
        qForm w (pairRow (k 0).1) (pairRow (k 1).1) (k 0).1 (k 1).1 :=
  ⟨exists_isExpansion w, exists_common_basis hn w (homologyModelEquiv w) hr,
    fun k m c hV => theoremA_common hn w (homologyModelEquiv w) k m c hV⟩

/-- **Theorem B for every closed braid with odd nullity `2 k + 1`**, with nothing assumed. -/
theorem main_theoremB (w : BraidWord (n + 1)) {k : ℕ}
    (hr : finrank ℤ (homologyModel w) = 2 * k + 1) :
    ∃ (e : Fin n ≃ Fin (n - (2 * k + 1)) ⊕ Fin (2 * k + 1)) (U V : Matrix (Fin n) (Fin n) ℤ)
      (C : Matrix (Fin (n - (2 * k + 1))) (Fin (n - (2 * k + 1))) ℤ),
      IsSplit (redMat w) U V e C ∧ IsUnit U.det ∧ IsUnit V.det ∧
      C.det.natAbs = Nat.card (Submodule.torsion ℤ (homologyModel w)) ∧ C.det ≠ 0 ∧
      (∃ m c, IsExpansion w.closure.jonesPolynomial m c) ∧
      ∀ m c, IsExpansion w.closure.jonesPolynomial m c → (∀ i < k + 1, c.coeff i = 0) ∧
        ∃ ε : ℤˣ, (k.factorial : ℤ) * c.coeff (k + 1) =
          ε * Top (ext0 (leftVec U e)) (ext0 (rightVec V e))
            (tensorQ w ^ k * (oddA w (greenMat U V e C) C.det).val +
              k • (tensorQ w ^ (k - 1) * (oddT w (greenMat U V e C) C.det).val)) := by
  obtain ⟨⟨κ⟩, ⟨y⟩⟩ := exists_bases w (homologyModelEquiv w) hr
  obtain ⟨e, U, V, C, hs, hU, hV, -, h2, h3⟩ := exists_split (redMat w) κ y
  have hC := det_ne_zero_of_split hs hU hV y h2
  exact ⟨e, U, V, C, hs, hU, hV, by rw [h3, card_torsion_H w (homologyModelEquiv w)], hC,
    exists_isExpansion w, fun m c hc => theoremB_split w hs hU hV hC m c hc⟩

end JonesFitting

open JonesFitting
#check @main_theoremA
#check @main_theoremB
#check @main_theoremA_common
#check @theoremA_two
#print axioms main_theoremA
#print axioms main_theoremB
#print axioms main_theoremA_common
#print axioms theoremA_common
#print axioms qForm_one_eq_zero
#print axioms qForm_alt_eq_zero
#print axioms pairing_burau
#print axioms theoremA
#print axioms theoremA_two
#print axioms theoremA_split
#print axioms theoremB
#print axioms theoremB_split
#print axioms theoremB_one
#print axioms closedSeries_even
#print axioms closedSeries_odd_pow
#print axioms exists_bases
#print axioms homologyModelEquiv
#print axioms exists_isExpansion
#print axioms greenMat_rat
#print axioms tensorQ_pow
#print axioms top_pairsElt
#print axioms qForm_append
#print axioms burauInt_cons
#print axioms torus36_coeff
#print axioms torus44_coeff_exact
#print axioms splitTrefoil_coeff
#print axioms trefoilUnknot_coeff
