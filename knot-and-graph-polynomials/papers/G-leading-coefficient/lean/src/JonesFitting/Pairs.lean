import JonesFitting.Braid

/-!
# Pairs, the tensor `Q` of a braid word, and the top coefficient

Notation of the paper (Section 2): `M = ℤ ^ N`, a *pair* is `f ψ` with a vector `f` and a form `ψ`.
Products of pairs live in the exterior algebra of `M × M` (vectors in the first factor, forms, written
as row vectors, in the second factor).
-/

open Matrix Finset TauCeti

namespace JonesFitting

variable {N : ℕ}

/-- A vector `f` and a form `ψ`, the form being given by its row of coefficients. -/
abbrev Pair (N : ℕ) : Type := (Fin N → ℤ) × (Fin N → ℤ)

/-! ### Products of the matrices `1 - f ψ` -/

/-- The product of the matrices `1 - f ψ` over a list of pairs. -/
def prodOne (L : List (Pair N)) : Matrix (Fin N) (Fin N) ℤ :=
  (L.map fun p => 1 - vecMulVec p.1 p.2).prod

/-- The matrix with the vectors `f` as columns. -/
def fMat (L : List (Pair N)) : Matrix (Fin N) (Fin L.length) ℤ := of fun a i => (L.get i).1 a

/-- The matrix with the forms `ψ` as rows. -/
def psiMat (L : List (Pair N)) : Matrix (Fin L.length) (Fin N) ℤ := of fun i a => (L.get i).2 a

/-- The upper triangular matrix with `1` on the diagonal and the numbers `ψ_p(f_q)` for `p < q`. -/
def upMat (L : List (Pair N)) : Matrix (Fin L.length) (Fin L.length) ℤ :=
  of fun p q => if p = q then 1 else if p < q then (L.get p).2 ⬝ᵥ (L.get q).1 else 0

theorem det_upMat (L : List (Pair N)) : (upMat L).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [upMat]
  · intro p q h
    have h' : q < p := h
    simp [upMat, h'.ne', h'.not_gt]

theorem prodOne_eq (L : List (Pair N)) : ∃ T : Matrix (Fin L.length) (Fin L.length) ℤ,
    T * upMat L = 1 ∧ prodOne L = 1 - fMat L * T * psiMat L := by
  induction L with
  | nil => exact ⟨1, by ext i; exact i.elim0, by ext a b; simp [prodOne]⟩
  | cons p L ih =>
    obtain ⟨T, hT, hP⟩ := ih
    let v : Fin L.length → ℤ := -(p.2 ᵥ* (fMat L * T))
    let T' : Matrix (Fin (L.length + 1)) (Fin (L.length + 1)) ℤ :=
      of (Fin.cons (Fin.cons 1 v) fun i => Fin.cons 0 (T i))
    have t00 : T' 0 0 = 1 := rfl
    have t0s : ∀ q : Fin L.length, T' 0 q.succ = v q := fun q => rfl
    have ts0 : ∀ q : Fin L.length, T' q.succ 0 = 0 := fun q => rfl
    have tss : ∀ i q : Fin L.length, T' i.succ q.succ = T i q := fun i q => rfl
    refine ⟨T', ?_, ?_⟩
    · have u00 : upMat (p :: L) (0 : Fin (L.length + 1)) (0 : Fin (L.length + 1)) = 1 := by
        simp [upMat]
      have u0s : ∀ q : Fin L.length, upMat (p :: L) (0 : Fin (L.length + 1)) q.succ =
          (p.2 ᵥ* fMat L) q := by
        intro q
        have h : (0 : Fin (L.length + 1)) ≠ q.succ := (Fin.succ_ne_zero q).symm
        have h1 : (0 : Fin (L.length + 1)) < q.succ := Fin.succ_pos q
        change (if (0 : Fin (L.length + 1)) = q.succ then (1 : ℤ) else
          if (0 : Fin (L.length + 1)) < q.succ then p.2 ⬝ᵥ (L.get q).1 else 0) = _
        rw [ite_eq_right h, ite_eq_left h1]; rfl
      have us0 : ∀ q : Fin L.length, upMat (p :: L) q.succ (0 : Fin (L.length + 1)) = 0 := by
        intro q
        change (if q.succ = (0 : Fin (L.length + 1)) then (1 : ℤ) else
          if q.succ < (0 : Fin (L.length + 1)) then (L.get q).2 ⬝ᵥ p.1 else 0) = _
        rw [ite_eq_right (Fin.succ_ne_zero q), ite_eq_right (by simp)]
      have uss : ∀ i q : Fin L.length, upMat (p :: L) i.succ q.succ = upMat L i q := by
        intro i q
        change (if i.succ = q.succ then (1 : ℤ) else if i.succ < q.succ then
          (L.get i).2 ⬝ᵥ (L.get q).1 else 0) = _
        simp only [Fin.succ_inj, Fin.succ_lt_succ_iff]; rfl
      ext i q
      change (T' * upMat (p :: L) : Matrix (Fin (L.length + 1)) (Fin (L.length + 1)) ℤ) i q =
        (1 : Matrix (Fin (L.length + 1)) (Fin (L.length + 1)) ℤ) i q
      change ∑ k : Fin (L.length + 1), T' i k * upMat (p :: L) k q = _
      rw [Fin.sum_univ_succ]
      have hv : ∀ q, ∑ k, v k * upMat L k q = -(p.2 ᵥ* fMat L) q := by
        intro q
        change (v ᵥ* upMat L) q = _
        rw [neg_vecMul, vecMul_vecMul, Matrix.mul_assoc, hT, Matrix.mul_one]; rfl
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) q
      · simp [t00, t0s, u00, us0]
      · simp only [t00, t0s, u0s, uss, hv]
        simp [(Fin.succ_ne_zero q).symm]
      · simp [ts0, tss, us0]
      · simp only [ts0, tss, uss, zero_mul, zero_add]
        have := congrFun (congrFun hT i) q
        rw [Matrix.mul_apply] at this
        rw [this]; simp [Matrix.one_apply]
    · have hft : ∀ a b, (fMat (p :: L) * T' * psiMat (p :: L)) a b =
          p.1 a * p.2 b + p.1 a * (v ᵥ* psiMat L) b + (fMat L * T * psiMat L) a b := by
        intro a b
        change ∑ q : Fin (L.length + 1), (∑ i : Fin (L.length + 1), fMat (p :: L) a i * T' i q) *
          psiMat (p :: L) q b = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.sum_univ_succ (n := L.length), t00, t0s, ts0, tss, mul_zero,
          Finset.sum_const_zero, add_zero, mul_one]
        have e1 : ∀ i : Fin L.length, fMat (p :: L) a i.succ = fMat L a i := fun i => rfl
        have e2 : ∀ i : Fin L.length, psiMat (p :: L) i.succ b = psiMat L i b := fun i => rfl
        have e3 : fMat (p :: L) a (0 : Fin (L.length + 1)) = p.1 a := rfl
        have e4 : psiMat (p :: L) (0 : Fin (L.length + 1)) b = p.2 b := rfl
        simp only [e1, e2, e3, e4, add_mul, Finset.sum_add_distrib, add_assoc]
        congr 2
        rw [vecMul, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      have h1 : prodOne (p :: L) = (1 - vecMulVec p.1 p.2) * prodOne L := by simp [prodOne]
      ext a b
      rw [h1, hP, Matrix.sub_apply, hft]
      have h2 : v ᵥ* psiMat L = -(p.2 ᵥ* (fMat L * T * psiMat L)) := by
        rw [neg_vecMul, vecMul_vecMul]
      rw [h2, sub_mul, one_mul, mul_sub, mul_one, vecMulVec_mul]
      simp only [Matrix.sub_apply, vecMulVec_apply, Pi.neg_apply]
      ring

/-! ### Pairs as elements of an exterior algebra -/

/-- The algebra in which products of pairs are formed: the exterior algebra of `M ⊕ M*`. -/
abbrev PairAlg (N : ℕ) : Type := ExteriorAlgebra ℤ ((Fin N → ℤ) × (Fin N → ℤ))

/-- The pair `f ψ` as an element of the exterior algebra. -/
noncomputable def pairElt (p : Pair N) : PairAlg N :=
  ExteriorAlgebra.ι ℤ (p.1, 0) * ExteriorAlgebra.ι ℤ (0, p.2)

/-- The product of a list of pairs. -/
noncomputable def pairsElt (L : List (Pair N)) : PairAlg N := (L.map pairElt).prod

theorem commute_pairElt (p : Pair N) (z : PairAlg N) : Commute (pairElt p) z := by
  have sw : ∀ a b : (Fin N → ℤ) × (Fin N → ℤ), ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b =
      -(ExteriorAlgebra.ι ℤ b * ExteriorAlgebra.ι ℤ a) := fun a b =>
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι v =>
    rw [Commute, SemiconjBy, pairElt, mul_assoc, sw (0, p.2) v, mul_neg, ← mul_assoc, sw (p.1, 0) v,
      neg_mul, neg_neg, mul_assoc]
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

theorem pairElt_mul_self (p : Pair N) : pairElt p * pairElt p = 0 := by
  have h := (commute_pairElt p (ExteriorAlgebra.ι ℤ (p.1, 0))).eq
  calc pairElt p * pairElt p = (pairElt p * ExteriorAlgebra.ι ℤ (p.1, 0)) *
        ExteriorAlgebra.ι ℤ (0, p.2) := by rw [mul_assoc]; rfl
    _ = 0 := by rw [h, pairElt, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul]

/-! ### The top coefficient -/

/-- The forms on `M ⊕ M*` that define the top coefficient, in the order `κ_1, y_1, κ_2, y_2, …`. -/
def topForm {ν : ℕ} (κ y : Fin ν → Fin N → ℤ) (a : ℕ) :
    ((Fin N → ℤ) × (Fin N → ℤ)) →ₗ[ℤ] ℤ :=
  if h : a / 2 < ν then
    if a % 2 = 0 then dotProductBilin ℤ ℤ (κ ⟨a / 2, h⟩) ∘ₗ LinearMap.fst ℤ _ _
    else dotProductBilin ℤ ℤ (y ⟨a / 2, h⟩) ∘ₗ LinearMap.snd ℤ _ _
  else 0

/-- The map `Top` of the paper, `eq:Top`: a linear map on the exterior algebra that is `0` on the
parts of degree different from `2 ν`, and `det κ_i(f_j) · det ψ_i(y_j)` on `f_1 ψ_1 ⋯ f_ν ψ_ν`
(`top_pairsElt`). -/
noncomputable def Top {ν : ℕ} (κ y : Fin ν → Fin N → ℤ) : PairAlg N →ₗ[ℤ] ℤ :=
  ExteriorAlgebra.liftAlternating fun i => if i = ν * 2 then
    (detRowAlternating (R := ℤ) (n := Fin i)).compLinearMap
      (LinearMap.pi fun a : Fin i => topForm κ y a) else 0

/-- The list `f_1, ψ_1, f_2, ψ_2, …` as a function on the natural numbers. -/
def flat (L : List (Pair N)) (a : ℕ) : (Fin N → ℤ) × (Fin N → ℤ) :=
  if a % 2 = 0 then ((L.getD (a / 2) 0).1, 0) else (0, (L.getD (a / 2) 0).2)

theorem prod_range_two {A : Type*} [Monoid A] (h : ℕ → A) (m : ℕ) :
    ((List.range (m * 2)).map h).prod =
      ((List.range m).map fun p => h (p * 2) * h (p * 2 + 1)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 2 = m * 2 + 1 + 1 by ring, List.range_succ, List.range_succ, List.range_succ]
    simp [ih]

theorem pairsElt_eq_ιMulti (L : List (Pair N)) :
    pairsElt L = ExteriorAlgebra.ιMulti ℤ (L.length * 2) (fun a => flat L a) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  have h1 : (List.ofFn fun a : Fin (L.length * 2) => ExteriorAlgebra.ι ℤ (flat L a)) =
      (List.range (L.length * 2)).map fun a => ExteriorAlgebra.ι ℤ (flat L a) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [h1, prod_range_two, pairsElt]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < L.length := by simpa using h1
  have e1 : i * 2 / 2 = i := by omega
  have e2 : i * 2 % 2 = 0 := by omega
  have e3 : (i * 2 + 1) / 2 = i := by omega
  have e4 : (i * 2 + 1) % 2 = 1 := by omega
  simp [flat, e3, pairElt, List.getElem?_eq_getElem hi]

/-- **The value of `Top` on a product of pairs**, which is its definition in the paper. -/
theorem top_pairsElt {ν : ℕ} (κ y : Fin ν → Fin N → ℤ) (L : List (Pair N)) (h : L.length = ν) :
    Top κ y (pairsElt L) = (of fun i j : Fin ν => κ i ⬝ᵥ (L.get (j.cast h.symm)).1).det *
      (of fun i j : Fin ν => (L.get (i.cast h.symm)).2 ⬝ᵥ y j).det := by
  subst h
  rw [pairsElt_eq_ιMulti, Top, ExteriorAlgebra.liftAlternating_apply_ιMulti, ite_eq_left rfl,
    AlternatingMap.compLinearMap_apply]
  change (of fun a b : Fin (L.length * 2) => topForm κ y b (flat L a)).det = _
  let e : Fin L.length ⊕ Fin L.length ≃ Fin (L.length * 2) :=
    ((Equiv.boolProdEquivSum _).symm.trans (Equiv.prodComm _ _)).trans
      ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv)
  have el : ∀ i, ((e (Sum.inl i) : Fin (L.length * 2)) : ℕ) = i * 2 := by
    intro i; simp [e, finProdFinEquiv, finTwoEquiv]; ring
  have er : ∀ i, ((e (Sum.inr i) : Fin (L.length * 2)) : ℕ) = i * 2 + 1 := by
    intro i; simp [e, finProdFinEquiv, finTwoEquiv]; ring
  have d1 : ∀ i : ℕ, i * 2 / 2 = i := by omega
  have d2 : ∀ i : ℕ, i * 2 % 2 = 0 := by omega
  have d3 : ∀ i : ℕ, (i * 2 + 1) / 2 = i := by omega
  have d4 : ∀ i : ℕ, (i * 2 + 1) % 2 = 1 := by omega
  rw [← det_submatrix_equiv_self e]
  have hb : (of fun a b : Fin (L.length * 2) => topForm κ y b (flat L a)).submatrix e e =
      fromBlocks (of fun i j : Fin L.length => κ i ⬝ᵥ (L.get j).1)ᵀ 0 0
        (of fun i j : Fin L.length => (L.get i).2 ⬝ᵥ y j) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [topForm, flat, el, er, d1, d2, d3, d4, dotProduct_comm]
  rw [hb, det_fromBlocks_zero₂₁, det_transpose]
  rfl

end JonesFitting
