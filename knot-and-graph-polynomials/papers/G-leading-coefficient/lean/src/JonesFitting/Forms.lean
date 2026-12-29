import JonesFitting.TheoremA

/-!
# `Q` as a function of two forms and two vectors, and Theorem A for nullity 2

`qForm w κ κ' y y'` is the number `Q(κ, κ'; y, y')` of the paper, `eq:function`, computed crossing by
crossing. It can be evaluated by a program.
-/

open Matrix Finset TauCeti Module

namespace JonesFitting

variable {n ν : ℕ}

/-- `Top` after the action of a letter is `Top` for the transported forms and vectors. -/
theorem top_act (κ y : Fin ν → Fin (n + 1) → ℤ) (l : Fin (n + 1 - 1) × ℤˣ) (z : PairAlg (n + 1)) :
    Top κ y (act l z) =
      Top (fun i => κ i ᵥ* letterMat l) (fun i => letterInv l *ᵥ y i) z := by
  suffices h : Top κ y ∘ₗ (act l).toLinearMap =
      Top (fun i => κ i ᵥ* letterMat l) (fun i => letterInv l *ᵥ y i) from LinearMap.congr_fun h z
  refine ExteriorAlgebra.lhom_ext fun i => ?_
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, act,
    ExteriorAlgebra.map_apply_ιMulti, Top, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split_ifs with hi
  · simp only [AlternatingMap.compLinearMap_apply]
    congr 1
    ext a b
    simp only [LinearMap.pi_apply, Function.comp_apply, topForm]
    split_ifs
    · simp [dotProduct_mulVec]
    · simp [dotProduct_comm, ← dotProduct_mulVec]
    · rfl
  · rfl

/-- The number `Q(κ, κ'; y, y')` of the paper, by the cocycle rule. The first crossing `σ_i^{±1}`
contributes `±` the product of the two `2 × 2` minors at the places `i, i + 1`. -/
def qForm : BraidWord (n + 1) → (κ κ' y y' : Fin (n + 1) → ℤ) → ℤ
  | [], _, _, _, _ => 0
  | l :: w, κ, κ', y, y' =>
    (l.2 : ℤ) * ((κ (BraidGroup.strand l.1) * κ' (BraidGroup.strandSucc l.1) -
        κ (BraidGroup.strandSucc l.1) * κ' (BraidGroup.strand l.1)) *
      (y (BraidGroup.strand l.1) * y' (BraidGroup.strandSucc l.1) -
        y (BraidGroup.strandSucc l.1) * y' (BraidGroup.strand l.1))) +
    qForm w (κ ᵥ* letterMat l) (κ' ᵥ* letterMat l) (letterInv l *ᵥ y) (letterInv l *ᵥ y')

/-- For nullity 2 the top coefficient of `Q` is the number `Q(κ_1, κ_2; y_1, y_2)`. -/
theorem top_tensorQ_two (w : BraidWord (n + 1)) (κ y : Fin 2 → Fin (n + 1) → ℤ) :
    Top κ y (tensorQ w) = qForm w (κ 0) (κ 1) (y 0) (y 1) := by
  induction w generalizing κ y with
  | nil => simp [tensorQ, qForm]
  | cons l w ih =>
    rw [tensorQ, map_add, top_act, ih, map_smul, qForm, top_pairsElt κ y (cutPairs l.1) rfl,
      det_fin_two, det_fin_two]
    congr 1
    simp only [of_apply, smul_eq_mul]
    simp [cutPairs]
    left; ring

/-- The cocycle rule `eq:cocycle` of the paper for the numbers `Q(κ, κ'; y, y')`. -/
theorem qForm_append (u v : BraidWord (n + 1)) (κ κ' y y' : Fin (n + 1) → ℤ)
    (z z' : Fin (n + 1) → ℤ) (hz : burauInt u *ᵥ z = y) (hz' : burauInt u *ᵥ z' = y') :
    qForm (u ++ v : List _) κ κ' y y' =
      qForm u κ κ' y y' + qForm v (κ ᵥ* burauInt u) (κ' ᵥ* burauInt u) z z' := by
  induction u generalizing κ κ' y y' with
  | nil =>
    have hB : burauInt ([] : List _) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := burauInt_nil
    rw [hB, one_mulVec] at hz hz'
    subst hz hz'
    rw [hB, vecMul_one, vecMul_one]
    simp [qForm]
  | cons l u ih =>
    have hB : burauInt (l :: u : List _) = letterMat l * burauInt u := burauInt_cons l u
    rw [hB, ← mulVec_mulVec] at hz hz'
    have h1 : burauInt u *ᵥ z = letterInv l *ᵥ y := by
      rw [← hz, mulVec_mulVec, letterInv_mul, one_mulVec]
    have h2 : burauInt u *ᵥ z' = letterInv l *ᵥ y' := by
      rw [← hz', mulVec_mulVec, letterInv_mul, one_mulVec]
    rw [List.cons_append, qForm, qForm, ih _ _ _ _ h1 h2, hB, vecMul_vecMul, vecMul_vecMul]
    ring

section

variable {H : Type*} [AddCommGroup H]

/-- **Theorem A for nullity 2, with the explicit sum over the crossings**:
`c_0 = 0` and `c_1 = ± |Tors H| · Q(κ_1, κ_2; y_1, y_2)`. -/
theorem theoremA_two (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w)
    (κ : Basis (Fin 2) ℤ (leftKer (redMat w))) (y : Basis (Fin 2) ℤ (rightKer (redMat w)))
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    c.coeff 0 = 0 ∧ ∃ ε : ℤˣ, c.coeff 1 = ε * (Nat.card (Submodule.torsion ℤ H) : ℤ) *
      qForm w (Fin.cons 0 (κ 0 : Fin n → ℤ)) (Fin.cons 0 (κ 1 : Fin n → ℤ))
        (Fin.cons 0 (y 0 : Fin n → ℤ)) (Fin.cons 0 (y 1 : Fin n → ℤ)) := by
  obtain ⟨h0, ε, h1⟩ := theoremA (j := 1) w e κ y m c hV
  refine ⟨h0 0 (by norm_num), ε, ?_⟩
  rw [pow_one, top_tensorQ_two] at h1
  simpa [ext0] using h1

end

/-- Theorem A when `U N V = diag(C, 0)` is given explicitly. This is the form for examples. -/
theorem theoremA_split {r : Type} [Fintype r] [DecidableEq r] (w : BraidWord (n + 1)) {j : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℤ} {e : Fin n ≃ r ⊕ Fin (2 * j)} {C : Matrix r r ℤ}
    (h : IsSplit (redMat w) U V e C) (hU : IsUnit U.det) (hV' : IsUnit V.det) (m : ℤ)
    (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    (∀ i < j, c.coeff i = 0) ∧ j.factorial * (c.coeff j).natAbs = C.det.natAbs *
      (Top (ext0 (leftVec U e)) (ext0 (rightVec V e)) (tensorQ w ^ j)).natAbs := by
  obtain ⟨h4, h5⟩ := closedSeries_even w h hU hV'
  obtain ⟨h6, h7⟩ := coeff_compare w m c hV j h4
  refine ⟨h6, ?_⟩
  have h8 := congrArg Int.natAbs h5
  simpa only [Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hU, Int.isUnit_iff_natAbs_eq.1 hV', one_mul,
    ← h7, Int.natAbs_natCast] using h8

end JonesFitting
