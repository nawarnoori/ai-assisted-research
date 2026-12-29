import JonesFitting.Split
import TauCeti.LinearAlgebra.FreeModule.CardQuotient

/-!
# Bases of the two kernels of a square integer matrix, and the torsion of its cokernel

For bases `κ` of the left kernel and `y` of the right kernel of `A` there are `U`, `V`, invertible over
`ℤ`, with `U A V = diag(C, 0)`, such that `κ` are the last rows of `U` and `y` the last columns of `V`.
Then `|det C|` is the order of the torsion subgroup of the cokernel of `A`.
-/

open Matrix Finset Module

namespace JonesFitting

variable {n ν : ℕ}

/-- The right kernel of a matrix. -/
abbrev rightKer (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) := LinearMap.ker A.mulVecLin

/-- The left kernel of a matrix: the row vectors `κ` with `κ A = 0`. -/
abbrev leftKer (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) := LinearMap.ker Aᵀ.mulVecLin

theorem mem_leftKer (A : Matrix (Fin n) (Fin n) ℤ) (κ : Fin n → ℤ) : κ ∈ leftKer A ↔ κ ᵥ* A = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]

/-- The cokernel of a matrix. -/
abbrev coker {m : Type} [Fintype m] (A : Matrix m m ℤ) : Type :=
  (m → ℤ) ⧸ LinearMap.range A.mulVecLin

theorem finrank_quot_ker (A : Matrix (Fin n) (Fin n) ℤ) :
    finrank ℤ ((Fin n → ℤ) ⧸ rightKer A) + finrank ℤ (rightKer A) = n := by
  rw [Submodule.finrank_quotient_add_finrank, finrank_fin_fun]

instance free_quot_ker (A : Matrix (Fin n) (Fin n) ℤ) :
    Module.Free ℤ ((Fin n → ℤ) ⧸ rightKer A) :=
  Module.Free.of_equiv A.mulVecLin.quotKerEquivRange.symm

/-- A basis of the right kernel is a part of a basis of `ℤ ^ n`. -/
theorem extend_basis (A : Matrix (Fin n) (Fin n) ℤ) (y : Basis (Fin ν) ℤ (rightKer A))
    (e : Fin n ≃ Fin (n - ν) ⊕ Fin ν) : ∃ V : Matrix (Fin n) (Fin n) ℤ, IsUnit V.det ∧
      ∀ i, rightVec V e i = y i := by
  have hy : finrank ℤ (rightKer A) = ν := by rw [finrank_eq_card_basis y, Fintype.card_fin]
  have hq : finrank ℤ ((Fin n → ℤ) ⧸ rightKer A) = n - ν := by
    have := finrank_quot_ker A; omega
  let bQ : Basis (Fin (n - ν)) ℤ ((Fin n → ℤ) ⧸ rightKer A) := (finBasis ℤ _).reindex (finCongr hq)
  let b : Basis (Fin n) ℤ (Fin n → ℤ) := (y.sumQuot bQ).reindex ((Equiv.sumComm _ _).trans e.symm)
  refine ⟨(Pi.basisFun ℤ (Fin n)).toMatrix b, ?_, fun i => ?_⟩
  · exact isUnit_det_of_right_inverse ((Pi.basisFun ℤ (Fin n)).toMatrix_mul_toMatrix_flip b)
  · ext a
    simp [rightVec, Basis.toMatrix_apply, b]

theorem card_equiv (y : Basis (Fin ν) ℤ (rightKer (n := n) A)) : Nonempty (Fin n ≃ Fin (n - ν) ⊕ Fin ν) := by
  have hy : finrank ℤ (rightKer A) = ν := by rw [finrank_eq_card_basis y, Fintype.card_fin]
  have := finrank_quot_ker A
  exact ⟨Fintype.equivOfCardEq (by simp; omega)⟩

/-- The torsion subgroups of `M` and of `M × T` have the same order if `T` is torsion-free. -/
theorem card_torsion_prod (M T : Type*) [AddCommGroup M] [AddCommGroup T] [Module.IsTorsionFree ℤ T] :
    Nat.card (Submodule.torsion ℤ (M × T)) = Nat.card (Submodule.torsion ℤ M) := by
  refine Nat.card_congr ⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨(x.1, 0), ?_⟩, fun x => ?_, fun x => rfl⟩
  · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 x.2
    exact (Submodule.mem_torsion_iff _).2 ⟨a, congrArg Prod.fst ha⟩
  · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 x.2
    exact (Submodule.mem_torsion_iff _).2 ⟨a, Prod.ext ha (smul_zero (A := T) (a : ℤ))⟩
  · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 x.2
    have h1 : (a : ℤ) • x.1.2 = 0 := congrArg Prod.snd ha
    have h2 : x.1.2 = 0 := (smul_eq_zero.1 h1).resolve_left (nonZeroDivisors.ne_zero a.2)
    exact Subtype.ext (Prod.ext rfl h2.symm)

theorem card_torsion_congr {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (f : M ≃ₗ[ℤ] M') :
    Nat.card (Submodule.torsion ℤ M) = Nat.card (Submodule.torsion ℤ M') := by
  refine Nat.card_congr (f.toEquiv.subtypeEquiv fun x => ?_)
  change x ∈ Submodule.torsion ℤ M ↔ f x ∈ Submodule.torsion ℤ M'
  rw [Submodule.mem_torsion_iff, Submodule.mem_torsion_iff]
  refine exists_congr fun a => ?_
  change (a : ℤ) • x = 0 ↔ (a : ℤ) • f x = 0
  rw [← map_smul, LinearEquiv.map_eq_zero_iff]

section split

variable {r : Type} [Fintype r] [DecidableEq r] {A U V : Matrix (Fin n) (Fin n) ℤ}
  {e : Fin n ≃ r ⊕ Fin ν} {C : Matrix r r ℤ}

omit [DecidableEq r] in
theorem split_mulVec (h : IsSplit A U V e C) (z : r ⊕ Fin ν → ℤ) (a : r ⊕ Fin ν) :
    (U *ᵥ (A *ᵥ (V *ᵥ (z ∘ e)))) (e.symm a) = Sum.elim (C *ᵥ (z ∘ Sum.inl)) 0 a := by
  have h1 : (U *ᵥ (A *ᵥ (V *ᵥ (z ∘ e)))) (e.symm a) =
      ((U * A * V).submatrix e.symm e.symm *ᵥ z) a := by
    simp only [mulVec_mulVec, ← Matrix.mul_assoc]
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [← e.symm.sum_comp]; simp
  rw [h1, h, fromBlocks_mulVec]
  rcases a with a | a <;> simp

omit [DecidableEq r] in
/-- The cokernel of `A` is the direct sum of the cokernel of `C` and `ℤ ^ ν`. -/
theorem coker_equiv (h : IsSplit A U V e C) (hU : IsUnit U.det) (hV : IsUnit V.det) :
    Nonempty (coker A ≃ₗ[ℤ] coker C × (Fin ν → ℤ)) := by
  let p₁ : (Fin n → ℤ) →ₗ[ℤ] (r → ℤ) := LinearMap.funLeft ℤ ℤ (fun a => e.symm (Sum.inl a)) ∘ₗ U.mulVecLin
  let p₂ : (Fin n → ℤ) →ₗ[ℤ] (Fin ν → ℤ) := LinearMap.funLeft ℤ ℤ (fun a => e.symm (Sum.inr a)) ∘ₗ U.mulVecLin
  let p : (Fin n → ℤ) →ₗ[ℤ] coker C × (Fin ν → ℤ) := (Submodule.mkQ _ ∘ₗ p₁).prod p₂
  have hUi : ∀ v, U *ᵥ (U⁻¹ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have hUi' : ∀ v, U⁻¹ *ᵥ (U *ᵥ v) = v := fun v => by rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  have hVi : ∀ v, V *ᵥ (V⁻¹ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv _ hV, one_mulVec]
  have hs : Function.Surjective p := by
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    refine ⟨U⁻¹ *ᵥ (Sum.elim x y ∘ e), Prod.ext ?_ ?_⟩
    · change Submodule.mkQ _ (fun a => (U *ᵥ (U⁻¹ *ᵥ (Sum.elim x y ∘ e))) (e.symm (Sum.inl a))) = _
      rw [hUi]; simp
    · change (fun a => (U *ᵥ (U⁻¹ *ᵥ (Sum.elim x y ∘ e))) (e.symm (Sum.inr a))) = _
      rw [hUi]; simp
  have hk : LinearMap.ker p = LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · intro v hv
      have h1 : Submodule.mkQ (LinearMap.range C.mulVecLin) (fun a => (U *ᵥ v) (e.symm (Sum.inl a))) = 0 :=
        congrArg Prod.fst (LinearMap.mem_ker.1 hv)
      have h2 : (fun a => (U *ᵥ v) (e.symm (Sum.inr a))) = 0 :=
        congrArg Prod.snd (LinearMap.mem_ker.1 hv)
      obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
      refine ⟨V *ᵥ (Sum.elim z 0 ∘ e), ?_⟩
      have h3 : U *ᵥ (A *ᵥ (V *ᵥ (Sum.elim z 0 ∘ e))) = U *ᵥ v := by
        ext a
        obtain ⟨a, rfl⟩ := e.symm.surjective a
        rw [split_mulVec h]
        rcases a with a | a
        · exact congrFun hz a
        · exact (congrFun h2 a).symm
      have h4 := congrArg (U⁻¹ *ᵥ ·) h3
      rw [mulVecLin_apply]
      simpa only [hUi'] using h4
    · rintro _ ⟨v, rfl⟩
      have h1 : ∀ a, (U *ᵥ (A *ᵥ v)) (e.symm a) =
          Sum.elim (C *ᵥ (((V⁻¹ *ᵥ v) ∘ e.symm) ∘ Sum.inl)) 0 a := by
        intro a
        rw [← split_mulVec h]
        have : ((V⁻¹ *ᵥ v) ∘ e.symm) ∘ e = V⁻¹ *ᵥ v := by ext; simp
        rw [this, hVi]
      refine LinearMap.mem_ker.2 (Prod.ext ?_ ?_)
      · change Submodule.mkQ _ (fun a => (U *ᵥ (A *ᵥ v)) (e.symm (Sum.inl a))) = 0
        simp only [h1, Sum.elim_inl]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
      · change (fun a => (U *ᵥ (A *ᵥ v)) (e.symm (Sum.inr a))) = 0
        ext a; simp only [h1, Sum.elim_inr]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (p.quotKerEquivOfSurjective hs)⟩

theorem det_ne_zero_of_split (h : IsSplit A U V e C) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (y : Basis (Fin ν) ℤ (rightKer A)) (hy : ∀ i, rightVec V e i = y i) : C.det ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hCz⟩ := exists_mulVec_eq_zero_iff.2 h0
  apply hz
  have h1 : U *ᵥ (A *ᵥ (V *ᵥ (Sum.elim z 0 ∘ e))) = 0 := by
    ext a
    obtain ⟨a, rfl⟩ := e.symm.surjective a
    rw [split_mulVec h]
    rcases a with a | a
    · exact congrFun hCz a
    · rfl
  have h2 : A *ᵥ (V *ᵥ (Sum.elim z 0 ∘ e)) = 0 := by
    have := congrArg (U⁻¹ *ᵥ ·) h1
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul U hU, Matrix.one_mul,
      mulVec_zero] using this
  let k : rightKer A := ⟨_, LinearMap.mem_ker.2 h2⟩
  have h3 : V *ᵥ (Sum.elim z 0 ∘ e) = V *ᵥ (Sum.elim (0 : r → ℤ) (y.repr k) ∘ e) := by
    have h4 : (k : Fin n → ℤ) = ∑ i, y.repr k i • (y i : Fin n → ℤ) := by
      refine (congrArg Subtype.val (y.sum_repr k)).symm.trans ?_
      rw [Submodule.coe_sum]; rfl
    refine h4.trans ?_
    ext a
    simp only [← hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, rightVec]
    rw [← e.symm.sum_comp, Fintype.sum_sum_type]
    simp [mul_comm]
  have h5 := congrArg (V⁻¹ *ᵥ ·) h3
  simp only [mulVec_mulVec, nonsing_inv_mul V hV, one_mulVec] at h5
  ext a
  have := congrFun h5 (e.symm (Sum.inl a))
  simpa using this

/-- `|det C|` is the order of the torsion subgroup of the cokernel of `A`. -/
theorem natAbs_det_eq_card_torsion (h : IsSplit A U V e C) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (hC : C.det ≠ 0) : C.det.natAbs = Nat.card (Submodule.torsion ℤ (coker A)) := by
  obtain ⟨f⟩ := coker_equiv h hU hV
  have h1 : Nat.card (coker C) = C.det.natAbs := by
    rw [Matrix.card_quotient_range_mulVecLin_eq_card_quotient_span_det hC,
      Nat.card_congr (Int.quotientSpanEquivZMod C.det).toEquiv, Nat.card_zmod]
  have hfin : Finite (coker C) := Nat.finite_of_card_ne_zero (by rw [h1]; omega)
  have htop : Submodule.torsion ℤ (coker C) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine (Submodule.mem_torsion_iff _).2
      ⟨⟨(Nat.card (coker C) : ℤ), mem_nonZeroDivisors_of_ne_zero (by rw [h1]; omega)⟩, ?_⟩
    change ((Nat.card (coker C) : ℕ) : ℤ) • x = 0
    rw [natCast_zsmul]; exact card_nsmul_eq_zero'
  rw [card_torsion_congr f, card_torsion_prod, htop, ← h1]
  exact (Nat.card_congr (Equiv.Set.univ _)).symm

end split

/-- **Bases of the kernels give a splitting.** -/
theorem exists_split (A : Matrix (Fin n) (Fin n) ℤ) (κ : Basis (Fin ν) ℤ (leftKer A))
    (y : Basis (Fin ν) ℤ (rightKer A)) :
    ∃ (e : Fin n ≃ Fin (n - ν) ⊕ Fin ν) (U V : Matrix (Fin n) (Fin n) ℤ)
      (C : Matrix (Fin (n - ν)) (Fin (n - ν)) ℤ), IsSplit A U V e C ∧ IsUnit U.det ∧ IsUnit V.det ∧
      (∀ i, leftVec U e i = κ i) ∧ (∀ i, rightVec V e i = y i) ∧
      C.det.natAbs = Nat.card (Submodule.torsion ℤ (coker A)) := by
  obtain ⟨e⟩ := card_equiv y
  obtain ⟨V, hV, hVy⟩ := extend_basis A y e
  obtain ⟨W, hW, hWκ⟩ := extend_basis Aᵀ κ e
  have hU : IsUnit Wᵀ.det := by rwa [det_transpose]
  let C : Matrix (Fin (n - ν)) (Fin (n - ν)) ℤ :=
    of fun a b => (Wᵀ * A * V) (e.symm (Sum.inl a)) (e.symm (Sum.inl b))
  have hs : IsSplit A Wᵀ V e C := by
    have h1 : ∀ a i, (Wᵀ * A * V) a (e.symm (Sum.inr i)) = 0 := by
      intro a i
      have h2 : A *ᵥ rightVec V e i = 0 := by rw [hVy]; exact LinearMap.mem_ker.1 (y i).2
      have h3 : (Wᵀ * A * V) a (e.symm (Sum.inr i)) = (Wᵀ *ᵥ (A *ᵥ rightVec V e i)) a := by
        rw [mulVec_mulVec]; rfl
      rw [h3, h2, mulVec_zero]; rfl
    have h1' : ∀ i a, (Wᵀ * A * V) (e.symm (Sum.inr i)) a = 0 := by
      intro i a
      have h2 : rightVec W e i ᵥ* A = 0 := by rw [hWκ]; exact (mem_leftKer _ _).1 (κ i).2
      have h3 : (Wᵀ * A * V) (e.symm (Sum.inr i)) a = ((rightVec W e i ᵥ* A) ᵥ* V) a := rfl
      rw [h3, h2, zero_vecMul]; rfl
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · exact h1 _ _
    · exact h1' _ _
    · exact h1 _ _
  exact ⟨e, Wᵀ, V, C, hs, hU, hV, hWκ, hVy,
    natAbs_det_eq_card_torsion hs hU hV (det_ne_zero_of_split hs hU hV y hVy)⟩

/-! ### The two kernels have the same rank, the rank of the cokernel -/

theorem finrank_ker_eq_coker (A : Matrix (Fin n) (Fin n) ℤ) :
    finrank ℤ (rightKer A) = finrank ℤ (coker A) := by
  change _ = finrank ℤ ((Fin n → ℤ) ⧸ LinearMap.range A.mulVecLin)
  have h1 := finrank_quot_ker A
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range A.mulVecLin)
  have h3 : finrank ℤ ((Fin n → ℤ) ⧸ rightKer A) = finrank ℤ (LinearMap.range A.mulVecLin) :=
    A.mulVecLin.quotKerEquivRange.finrank_eq
  rw [finrank_fin_fun] at h2
  omega

theorem finrank_leftKer_le (A : Matrix (Fin n) (Fin n) ℤ) :
    finrank ℤ (leftKer A) ≤ finrank ℤ (rightKer A) := by
  -- the kernel of `Aᵀ A` is the kernel of `A`, and `rank (Aᵀ A) ≤ rank Aᵀ`
  have h1 : rightKer (Aᵀ * A) = rightKer A := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      have h2 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
        rw [← mulVec_mulVec] at h
        rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
      exact dotProduct_self_eq_zero.1 h2
    · intro h; rw [← mulVec_mulVec, h, mulVec_zero]
  have h3 := rank_mul_le_left Aᵀ A
  have r1 : ∀ B : Matrix (Fin n) (Fin n) ℤ, B.rank + finrank ℤ (rightKer B) = n := fun B => by
    have := finrank_quot_ker B
    have h3 : finrank ℤ ((Fin n → ℤ) ⧸ rightKer B) = B.rank :=
      B.mulVecLin.quotKerEquivRange.finrank_eq
    omega
  have r2 := r1 (Aᵀ * A)
  rw [h1] at r2
  have r3 := r1 Aᵀ
  have r4 := r1 A
  change finrank ℤ (rightKer Aᵀ) ≤ _
  omega

theorem finrank_leftKer (A : Matrix (Fin n) (Fin n) ℤ) :
    finrank ℤ (leftKer A) = finrank ℤ (rightKer A) := by
  refine le_antisymm (finrank_leftKer_le A) ?_
  have h := finrank_leftKer_le Aᵀ
  rwa [leftKer, transpose_transpose] at h

end JonesFitting
