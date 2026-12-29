import JonesFitting.Pairs

/-!
# Determinants of small-rank corrections of a singular matrix

`U A V = diag(C, 0)` with a zero block of size `ν`. Corrections of rank `ν` have the determinant
`det C · det(κ F) · det(Ψ y)` up to `det U · det V`, where `κ` are the last rows of `U` and `y` the last
columns of `V`. Minors of `A` of size larger than that of `C` vanish.
-/

open Matrix Finset

namespace JonesFitting

theorem det_corner {R r ν : Type*} [CommRing R] [Fintype r] [Fintype ν] [DecidableEq r]
    [DecidableEq ν] (C : Matrix r r R) (A₁ : Matrix r ν R) (A₂ : Matrix ν ν R) (B₁ : Matrix ν r R)
    (B₂ : Matrix ν ν R) :
    (fromBlocks C 0 0 0 + fromBlocks (A₁ * B₁) (A₁ * B₂) (A₂ * B₁) (A₂ * B₂)).det =
      C.det * A₂.det * B₂.det := by
  have h : fromBlocks C 0 0 0 + fromBlocks (A₁ * B₁) (A₁ * B₂) (A₂ * B₁) (A₂ * B₂) =
      fromBlocks 1 A₁ 0 A₂ * fromBlocks C 0 B₁ B₂ := by
    simp [fromBlocks_multiply, fromBlocks_add]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one]; ring

variable {n ν : ℕ} {r : Type} [Fintype r] [DecidableEq r]


/-- `U A V` is the block matrix `diag(C, 0)`, the rows and columns being numbered by `e`. -/
def IsSplit (A U V : Matrix (Fin n) (Fin n) ℤ) (e : Fin n ≃ r ⊕ Fin ν) (C : Matrix r r ℤ) : Prop :=
  (U * A * V).submatrix e.symm e.symm = fromBlocks C 0 0 0

/-- The last `ν` rows of `U`. -/
def leftVec (U : Matrix (Fin n) (Fin n) ℤ) (e : Fin n ≃ r ⊕ Fin ν) (i : Fin ν) : Fin n → ℤ :=
  U (e.symm (Sum.inr i))

/-- The last `ν` columns of `V`. -/
def rightVec (V : Matrix (Fin n) (Fin n) ℤ) (e : Fin n ≃ r ⊕ Fin ν) (i : Fin ν) : Fin n → ℤ :=
  fun a => V a (e.symm (Sum.inr i))

theorem det_add_of_split {A U V : Matrix (Fin n) (Fin n) ℤ} {e : Fin n ≃ r ⊕ Fin ν}
    {C : Matrix r r ℤ} (h : IsSplit A U V e C) (F : Matrix (Fin n) (Fin ν) ℤ)
    (P : Matrix (Fin ν) (Fin n) ℤ) :
    U.det * V.det * (A + F * P).det = C.det *
      (of fun i j => leftVec U e i ⬝ᵥ fun a => F a j).det *
      (of fun i j => P i ⬝ᵥ rightVec V e j).det := by
  have h1 : U.det * V.det * (A + F * P).det = (U * (A + F * P) * V).det := by
    rw [det_mul, det_mul]; ring
  rw [h1, ← det_submatrix_equiv_self e.symm]
  have h2 : (U * (A + F * P) * V).submatrix e.symm e.symm =
      (U * A * V).submatrix e.symm e.symm +
        ((U * F).submatrix e.symm id * (P * V).submatrix id e.symm) := by
    have h4 : U * (A + F * P) * V = U * A * V + U * F * (P * V) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [h4]; rfl
  have h3 : (U * F).submatrix e.symm id * (P * V).submatrix id e.symm =
      fromBlocks ((of fun i j => (U * F) (e.symm (Sum.inl i)) j) * of fun i j => (P * V) i (e.symm (Sum.inl j)))
        ((of fun i j => (U * F) (e.symm (Sum.inl i)) j) * of fun i j => (P * V) i (e.symm (Sum.inr j)))
        ((of fun i j => (U * F) (e.symm (Sum.inr i)) j) * of fun i j => (P * V) i (e.symm (Sum.inl j)))
        ((of fun i j => (U * F) (e.symm (Sum.inr i)) j) * of fun i j => (P * V) i (e.symm (Sum.inr j))) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> rfl
  rw [h2, h, h3, det_corner]
  rfl

omit [DecidableEq r] in
/-- Minors of `A` that are larger than `C` vanish. -/
theorem minorIdeal_eq_bot {A U V : Matrix (Fin n) (Fin n) ℤ} {e : Fin n ≃ r ⊕ Fin ν}
    {C : Matrix r r ℤ} (h : IsSplit A U V e C) (hU : IsUnit U.det) (hV : IsUnit V.det) {q : ℕ}
    (hq : n < q + ν) : minorIdeal A q = ⊥ := by
  have hz : ∀ a (i : Fin ν), (U * A * V) a (e.symm (Sum.inr i)) = 0 := by
    intro a i
    have := congrFun (congrFun h (e a)) (Sum.inr i)
    rw [submatrix_apply, Equiv.symm_apply_apply] at this
    rw [this]
    rcases e a with b | b <;> rfl
  set W := U⁻¹ * (U * A * V) with hW
  have hWz : ∀ a (i : Fin ν), W a (e.symm (Sum.inr i)) = 0 := by
    intro a i
    rw [hW, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hz, mul_zero]
  have hA : A = W * V⁻¹ := by
    rw [hW, Matrix.mul_assoc U A V, nonsing_inv_mul_cancel_left _ _ hU,
      mul_nonsing_inv_cancel_right _ _ hV]
  have hs : A = 0 + ∑ k : r, vecMulVec (fun a => W a (e.symm (Sum.inl k)))
      (V⁻¹ (e.symm (Sum.inl k))) := by
    ext a b
    rw [zero_add, Matrix.sum_apply]
    conv_lhs => rw [hA, Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type]
    simp [hWz, vecMulVec_apply]
  have hc : Fintype.card r + ν = n := by
    have := Fintype.card_congr e; simpa using this.symm
  rw [hs, eq_bot_iff]
  refine (minorIdeal_add_sum univ _ _ _ q).trans ?_
  refine Ideal.span_le.2 ?_
  rintro _ ⟨f, g, rfl⟩
  have : 0 < q - (univ : Finset r).card := by rw [Finset.card_univ]; omega
  have : Nonempty (Fin (q - (univ : Finset r).card)) := ⟨⟨0, this⟩⟩
  have h0 : (0 : Matrix (Fin n) (Fin n) ℤ).submatrix f g = 0 := rfl
  rw [h0, det_zero]
  simp

end JonesFitting
