import JonesFitting.Compare
import JonesFitting.Kernels

/-!
# Theorem A

For the closure of a braid word whose group `H` has rank `2 j`, the coefficients `c_0, …, c_{j-1}`
vanish and `j! c_j = ± |Tors H| · Top(Q ^ j)`.
-/

open Matrix Finset TauCeti Module

namespace JonesFitting

variable {n : ℕ}

/-- The cokernel of `1 - B` is the direct sum of the cokernel of `N` and `ℤ`. -/
theorem colouringModule_equiv (w : BraidWord (n + 1)) :
    Nonempty (colouringModule w ≃ₗ[ℤ] coker (redMat w) × ℤ) := by
  let tail : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.funLeft ℤ ℤ Fin.succ
  let a : Fin (n + 1) → ℤ := fun k => (-1) ^ (k : ℕ)
  let p : (Fin (n + 1) → ℤ) →ₗ[ℤ] coker (redMat w) × ℤ :=
    (Submodule.mkQ _ ∘ₗ tail).prod (dotProductBilin ℤ ℤ a)
  have ha : ∀ v : Fin (n + 1) → ℤ, a ⬝ᵥ v = v 0 + ∑ i : Fin n, a i.succ * v i.succ := fun v => by
    rw [dotProduct, Fin.sum_univ_succ]; simp [a]
  have h1 : ∀ v, a ⬝ᵥ ((burauInt w - 1) *ᵥ v) = 0 := fun v => by
    rw [dotProduct_mulVec, alt_vecMul, zero_dotProduct]
  have hone : (burauInt w - 1) *ᵥ (1 : Fin (n + 1) → ℤ) = 0 := by
    have := TauCeti.KnotTheory.burau_sub_one_mulVec_one (-1 : ℤˣ) w.toBraid
    simpa only [burauInt] using this
  have hs : Function.Surjective p := by
    rintro ⟨x, k⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    refine ⟨Fin.cons (k - ∑ i : Fin n, a i.succ * x i) x, Prod.ext ?_ ?_⟩
    · rfl
    · change a ⬝ᵥ _ = k
      rw [ha]; simp
  have hk : LinearMap.ker p = LinearMap.range (burauInt w - 1).mulVecLin := by
    apply le_antisymm
    · intro v hv
      have h2 : Submodule.mkQ (LinearMap.range (redMat w).mulVecLin) (tail v) = 0 :=
        congrArg Prod.fst (LinearMap.mem_ker.1 hv)
      have h3 : a ⬝ᵥ v = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hv)
      obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
      refine ⟨-(Fin.cons 0 z : Fin (n + 1) → ℤ), ?_⟩
      set v' := (burauInt w - 1).mulVecLin (-(Fin.cons 0 z : Fin (n + 1) → ℤ)) with hv'
      have h4 : ∀ i : Fin n, v' i.succ = v i.succ := by
        intro i
        have h5 := congrFun hz i
        rw [mulVecLin_apply, redMat_mulVec] at h5
        rw [hv', mulVecLin_apply, mulVec_neg, ← neg_mulVec, neg_sub, h5]; rfl
      have h5 : a ⬝ᵥ v' = 0 := h1 _
      rw [ha] at h3 h5
      simp only [h4] at h5
      ext i
      refine Fin.cases (by linarith) h4 i
    · rintro _ ⟨v, rfl⟩
      refine LinearMap.mem_ker.2 (Prod.ext ?_ (h1 v))
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨fun i => v 0 - v i.succ, ?_⟩
      ext i
      rw [mulVecLin_apply, redMat_mulVec]
      have h6 : (Fin.cons 0 (fun i : Fin n => v 0 - v i.succ) : Fin (n + 1) → ℤ) = v 0 • 1 - v := by
        ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
      have h7 : (1 - burauInt w) *ᵥ (v 0 • (1 : Fin (n + 1) → ℤ) - v) = (burauInt w - 1) *ᵥ v := by
        rw [← neg_sub (burauInt w), neg_mulVec, mulVec_sub, mulVec_smul, hone]; simp
      rw [h6, h7]; rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (p.quotKerEquivOfSurjective hs)⟩

theorem finrank_prod_int (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    finrank ℤ (M × ℤ) = finrank ℤ M + 1 := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (LinearMap.fst ℤ M ℤ))
  have h2 := ((LinearMap.fst ℤ M ℤ).quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq
  have h3 : finrank ℤ (LinearMap.ker (LinearMap.fst ℤ M ℤ)) = 1 := by
    rw [LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective, finrank_self]
  omega

section

variable {H : Type*} [AddCommGroup H]

theorem card_torsion_H (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) :
    Nat.card (Submodule.torsion ℤ (coker (redMat w))) = Nat.card (Submodule.torsion ℤ H) := by
  obtain ⟨f⟩ := colouringModule_equiv w
  rw [← card_torsion_prod H ℤ, card_torsion_congr (e.trans f), card_torsion_prod]

theorem finrank_H [Module.Finite ℤ H] (w : BraidWord (n + 1))
    (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) :
    finrank ℤ (rightKer (redMat w)) = finrank ℤ H := by
  obtain ⟨f⟩ := colouringModule_equiv w
  have h := (e.trans f).finrank_eq
  rw [finrank_prod_int, finrank_prod_int] at h
  rw [finrank_ker_eq_coker]; omega

/-- **Theorem A of the paper, for every closed braid and every even nullity `2 j`** (up to sign).
`κ` and `y` are any bases of the left and of the right kernel of `N`, so the nullity is `2 j`; they are
extended by `0` in the first place, as in the paper. -/
theorem theoremA (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) {j : ℕ}
    (κ : Basis (Fin (2 * j)) ℤ (leftKer (redMat w))) (y : Basis (Fin (2 * j)) ℤ (rightKer (redMat w)))
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    (∀ i < j, c.coeff i = 0) ∧
    ∃ ε : ℤˣ, (j.factorial : ℤ) * c.coeff j = ε * (Nat.card (Submodule.torsion ℤ H) : ℤ) *
      Top (ext0 fun i => (κ i : Fin n → ℤ)) (ext0 fun i => (y i : Fin n → ℤ)) (tensorQ w ^ j) := by
  obtain ⟨e', U, V, C, hs, hU, hV', h1, h2, h3⟩ := exists_split (redMat w) κ y
  obtain ⟨h4, h5⟩ := closedSeries_even w hs hU hV'
  obtain ⟨h6, h7⟩ := coeff_compare w m c hV j h4
  refine ⟨h6, ?_⟩
  rw [funext h1, funext h2] at h5
  rw [card_torsion_H w e] at h3
  have h8 := congrArg Int.natAbs h5
  simp only [Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hU, Int.isUnit_iff_natAbs_eq.1 hV', one_mul,
    h3, ← h7] at h8
  have h9 : ((j.factorial : ℤ) * c.coeff j).natAbs = ((Nat.card (Submodule.torsion ℤ H) : ℤ) *
      Top (ext0 fun i => (κ i : Fin n → ℤ)) (ext0 fun i => (y i : Fin n → ℤ))
        (tensorQ w ^ j)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, h8]; simp
  rcases Int.natAbs_eq_natAbs_iff.1 h9 with h | h
  · exact ⟨1, by rw [h]; simp⟩
  · exact ⟨-1, by rw [h]; simp⟩

/-- If `H` has rank `ν`, both kernels have bases with `ν` elements. -/
theorem exists_bases [Module.Finite ℤ H] (w : BraidWord (n + 1))
    (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) {ν : ℕ} (hr : finrank ℤ H = ν) :
    Nonempty (Basis (Fin ν) ℤ (leftKer (redMat w))) ∧
      Nonempty (Basis (Fin ν) ℤ (rightKer (redMat w))) := by
  have h1 : finrank ℤ (rightKer (redMat w)) = ν := (finrank_H w e).trans hr
  have h2 : finrank ℤ (leftKer (redMat w)) = ν := (finrank_leftKer _).trans h1
  exact ⟨⟨(finBasis ℤ _).reindex (finCongr h2)⟩, ⟨(finBasis ℤ _).reindex (finCongr h1)⟩⟩

end

end JonesFitting
