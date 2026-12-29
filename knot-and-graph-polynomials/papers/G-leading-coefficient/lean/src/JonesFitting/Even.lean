import JonesFitting.Series
import TauCeti.KnotTheory.Burau.Alexander

/-!
# Theorem A: the first coefficient for even nullity

`redMat w` is the matrix `N = 1 - pr B inc` of the paper, `eq:N`. If `U N V = diag(C, 0)` with a
zero block of size `ν = 2 j`, then `j! c_j = ± det C · Top(Q ^ j)`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries

namespace JonesFitting

variable {n ν : ℕ}

/-- The matrix `N` of the paper, `eq:N`: the matrix `1 - B` without its first row and column. -/
def redMat (w : BraidWord (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  1 - (burauInt w).submatrix Fin.succ Fin.succ

/-- The determinant that belongs to a choice of crossings, at `t = -1`. -/
noncomputable def choiceDet (w : BraidWord (n + 1)) (L : List (Pair (n + 1))) : ℤ :=
  (1 - (prodOne L * burauInt w).submatrix Fin.succ Fin.succ).det

/-- The columns `pr f`. -/
def colMat (L : List (Pair (n + 1))) : Matrix (Fin n) (Fin L.length) ℤ :=
  (fMat L).submatrix Fin.succ id

/-- The rows `ψ B inc`. -/
def rowMat (w : BraidWord (n + 1)) (L : List (Pair (n + 1))) : Matrix (Fin L.length) (Fin n) ℤ :=
  (psiMat L * burauInt w).submatrix id Fin.succ

theorem one_sub_choice (w : BraidWord (n + 1)) (L : List (Pair (n + 1))) :
    ∃ T : Matrix (Fin L.length) (Fin L.length) ℤ, T * upMat L = 1 ∧
      1 - (prodOne L * burauInt w).submatrix Fin.succ Fin.succ =
        redMat w + colMat L * (T * rowMat w L) := by
  obtain ⟨T, hT, hP⟩ := prodOne_eq L
  refine ⟨T, hT, ?_⟩
  have h1 : colMat L * (T * rowMat w L) =
      (fMat L * (T * (psiMat L * burauInt w))).submatrix Fin.succ Fin.succ := by
    ext a b; rfl
  rw [h1, hP, sub_mul, one_mul, redMat]
  simp only [Matrix.mul_assoc]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, submatrix_apply]
  ring

/-! ### The value of one term -/

theorem det_open (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧) :
    (1 + diagonal (ratioS n) * Z).det = (1 + tS • Z.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have h : (1 + diagonal (ratioS n) * Z).submatrix Fin.succ (Fin.succAbove 0) =
        1 + tS • Z.submatrix Fin.succ Fin.succ := by
      ext1 a b
      simp [ratioS, diagonal_mul, Matrix.one_apply]
    rw [h]; simp [ratioS, diagonal_mul]
  · intro b _
    have hb : (0 : Fin (n + 1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
    simp [ratioS, diagonal_mul, hb]

theorem value_split {w : BraidWord (n + 1)} {t : Term n} {Y : Matrix _ _ ℤ⟦X⟧}
    (h : t.Z = toS (prodOne t.L * burauInt w) + (X : ℤ⟦X⟧) • Y) :
    1 + tS • t.Z.submatrix Fin.succ Fin.succ =
      toS (1 - (prodOne t.L * burauInt w).submatrix Fin.succ Fin.succ) +
        (X : ℤ⟦X⟧) • (t.Z - Y).submatrix Fin.succ Fin.succ := by
  ext1 a b
  have h1 := congrFun (congrFun h a.succ) b.succ
  simp only [toR, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at h1
  have h2 : (Int.castRingHom ℤ⟦X⟧) ((1 : Matrix (Fin n) (Fin n) ℤ) a b) =
      (1 : Matrix (Fin n) (Fin n) ℤ⟦X⟧) a b := by
    by_cases hab : a = b
    · subst hab; rw [one_apply_eq, one_apply_eq, map_one]
    · rw [one_apply_ne hab, one_apply_ne hab, map_zero]
  simp only [toR, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Matrix.sub_apply,
    submatrix_apply, map_sub, h2, tS]
  linear_combination -h1

theorem dvd_of_mem_mixed {A : Matrix (Fin n) (Fin n) ℤ}
    (hb : ∀ q, n < q + ν → minorIdeal A q = ⊥) {z : ℤ⟦X⟧} {q i : ℕ}
    (hz : z ∈ mixedIdeal (X : ℤ⟦X⟧) (toS A) q) (hi : n + i ≤ q + ν) : X ^ i ∣ z := by
  refine Ideal.mem_span_singleton.1 ((iSup_le fun l => ?_ :
    mixedIdeal (X : ℤ⟦X⟧) (toS A) q ≤ Ideal.span {X ^ i}) hz)
  by_cases hl : i ≤ l
  · refine Ideal.mul_le_left.trans ?_
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow _ hl
  · have h0 : minorIdeal (toS A) (q - l) = ⊥ := by
      rw [eq_bot_iff]
      refine (minorIdeal_toR_le A _).trans ?_
      rw [hb _ (by omega), Ideal.map_bot]
    rw [h0, Ideal.mul_bot]; exact bot_le

theorem X_pow_dvd_det {w : BraidWord (n + 1)} {t : Term n} (ht : Good w t)
    (hb : ∀ q, n < q + ν → minorIdeal (redMat w) q = ⊥) {i : ℕ} (hν : ν ≤ n)
    (hi : t.L.length + i ≤ ν) : (X : ℤ⟦X⟧) ^ i ∣ (1 + diagonal (ratioS n) * t.Z).det := by
  obtain ⟨m, u, Y, h1, h2, h3⟩ := ht
  obtain ⟨T, -, hT⟩ := one_sub_choice w t.L
  rw [det_open, value_split h3, hT]
  have h4 : toS (redMat w + colMat t.L * (T * rowMat w t.L)) +
        (X : ℤ⟦X⟧) • (t.Z - Y).submatrix Fin.succ Fin.succ =
      toS (redMat w) + (X : ℤ⟦X⟧) • (t.Z - Y).submatrix Fin.succ Fin.succ +
        ∑ k, vecMulVec (fun a => ((colMat t.L a k : ℤ) : ℤ⟦X⟧))
          (fun b => (((T * rowMat w t.L) k b : ℤ) : ℤ⟦X⟧)) := by
    ext1 a b
    simp only [toR, Matrix.add_apply, map_apply, Matrix.sum_apply, vecMulVec_apply, map_add,
      Matrix.mul_apply (M := colMat t.L), map_sum, map_mul, eq_intCast]
    ring
  rw [h4]
  refine dvd_of_mem_mixed hb (det_mem_mixedIdeal _ _ _ _ _) ?_
  rw [Fintype.card_fin]; omega

theorem X_pow_dvd_value {w : BraidWord (n + 1)} {t : Term n} (ht : Good w t) {m : ℕ}
    (hm : t.L.length = 2 * m) : (X : ℤ⟦X⟧) ^ m ∣ t.c := by
  obtain ⟨m', u, Y, h1, h2, h3⟩ := ht
  obtain rfl : m' = m := by omega
  rw [h2]; exact ⟨PowerSeries.C t.s * (1 + X * u), by ring⟩

theorem coeff_value {w : BraidWord (n + 1)} {t : Term n} (ht : Good w t) {m : ℕ}
    (hm : t.L.length = 2 * m) : coeff m t.value = t.s * choiceDet w t.L := by
  obtain ⟨m', u, Y, h1, h2, h3⟩ := ht
  obtain rfl : m' = m := by omega
  have h4 : t.value = X ^ m' * (PowerSeries.C t.s * ((1 + X * u) * (1 + diagonal (ratioS n) * t.Z).det)) := by
    rw [Term.value, h2]; ring
  rw [h4, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_C_mul, coeff_zero_eq_constantCoeff_apply,
    map_mul, det_open, value_split h3, RingHom.map_det]
  have h5 : (constantCoeff (R := ℤ)).mapMatrix (toS (1 - (prodOne t.L * burauInt w).submatrix Fin.succ
      Fin.succ) + (X : ℤ⟦X⟧) • (t.Z - Y).submatrix Fin.succ Fin.succ) =
      1 - (prodOne t.L * burauInt w).submatrix Fin.succ Fin.succ := by
    ext1 a b
    simp only [RingHom.mapMatrix_apply, map_apply, toR, Matrix.add_apply, Matrix.smul_apply, map_add,
      smul_eq_mul, map_mul, constantCoeff_X, zero_mul, add_zero, eq_intCast, map_intCast]
    simp
  rw [h5, choiceDet]; simp

/-! ### The coefficients of `closedSeries` for even nullity -/

theorem coeff_sum (L : List (Term n)) (i : ℕ) :
    coeff i (L.map Term.value).sum = (L.map fun t => coeff i t.value).sum := by
  rw [map_list_sum, List.map_map]; rfl

theorem coeff_lt_of_dvd {f : ℤ⟦X⟧} {i k : ℕ} (h : X ^ k ∣ f) (hi : i < k) : coeff i f = 0 :=
  PowerSeries.X_pow_dvd_iff.1 h i hi

/-- The coefficients of `closedSeries w` below `ν / 2` vanish. -/
theorem coeff_closedSeries_eq_zero (w : BraidWord (n + 1)) (hν : ν ≤ n)
    (hb : ∀ q, n < q + ν → minorIdeal (redMat w) q = ⊥) {i : ℕ} (hi : 2 * i < ν) :
    coeff i (closedSeries w) = 0 := by
  rw [closedSeries, coeff_sum]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
  have hg := allTerms_good w t ht
  obtain ⟨m, -, -, hm, -⟩ := id hg
  by_cases hmi : i < m
  · exact coeff_lt_of_dvd ((X_pow_dvd_value hg hm).mul_right _) hmi
  · have h1 := mul_dvd_mul (X_pow_dvd_value hg hm)
      (X_pow_dvd_det hg hb (i := ν - 2 * m) hν (by omega))
    rw [← pow_add] at h1
    exact coeff_lt_of_dvd h1 (by omega)

/-- For `ν = 2 j` the coefficient `c_j` is a sum over the choices of `j` crossings. -/
theorem coeff_closedSeries_even (w : BraidWord (n + 1)) {j : ℕ} (hν : 2 * j ≤ n)
    (hb : ∀ q, n < q + 2 * j → minorIdeal (redMat w) q = ⊥) :
    coeff j (closedSeries w) = ((choices w).map fun t =>
      if t.2.length = 2 * j then t.1 * choiceDet w t.2 else 0).sum := by
  rw [closedSeries, coeff_sum, choices_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hg := allTerms_good w t ht
  obtain ⟨m, -, -, hm, -⟩ := id hg
  simp only [Function.comp_apply]
  split_ifs with h
  · exact coeff_value hg h
  · by_cases hmi : j < m
    · exact coeff_lt_of_dvd ((X_pow_dvd_value hg hm).mul_right _) hmi
    · have h1 := mul_dvd_mul (X_pow_dvd_value hg hm)
        (X_pow_dvd_det hg hb (i := 2 * j - 2 * m) hν (by omega))
      rw [← pow_add] at h1
      exact coeff_lt_of_dvd h1 (by omega)

/-! ### Kernels -/

theorem alt_vecMul (w : BraidWord (n + 1)) :
    (fun k : Fin (n + 1) => (-1 : ℤ) ^ (k : ℕ)) ᵥ* (burauInt w - 1) = 0 := by
  have h := TauCeti.KnotTheory.geom_vecMul_burau_sub_one (-1 : ℤˣ) w.toBraid
  simpa only [Units.val_neg, Units.val_one, burauInt] using h

theorem redMat_mulVec (w : BraidWord (n + 1)) (y : Fin n → ℤ) (a : Fin n) :
    (redMat w *ᵥ y) a = ((1 - burauInt w) *ᵥ (Fin.cons 0 y : Fin (n + 1) → ℤ)) a.succ := by
  simp [redMat, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

/-- Lemma 2.1 (a) of the paper: the right kernel of `N` consists of the colourings of the closed
braid in which the first strand has the colour `0`. -/
theorem redMat_mulVec_eq_zero (w : BraidWord (n + 1)) (y : Fin n → ℤ) :
    redMat w *ᵥ y = 0 ↔
      burauInt w *ᵥ (Fin.cons 0 y : Fin (n + 1) → ℤ) = (Fin.cons 0 y : Fin (n + 1) → ℤ) := by
  set z : Fin (n + 1) → ℤ := Fin.cons 0 y
  constructor
  · intro h
    have h1 : ∀ a : Fin n, ((1 - burauInt w) *ᵥ z) a.succ = 0 := fun a => by
      rw [← redMat_mulVec, h]; rfl
    have h2 : (fun k : Fin (n + 1) => (-1 : ℤ) ^ (k : ℕ)) ⬝ᵥ ((1 - burauInt w) *ᵥ z) = 0 := by
      rw [dotProduct_mulVec, ← neg_sub, vecMul_neg, alt_vecMul]; simp
    rw [dotProduct, Fin.sum_univ_succ, Finset.sum_eq_zero (fun a _ => by rw [h1, mul_zero])] at h2
    have h3 : (1 - burauInt w) *ᵥ z = 0 := by
      ext a
      refine Fin.cases ?_ (fun a => h1 a) a
      simpa using h2
    rw [sub_mulVec, one_mulVec] at h3
    exact (sub_eq_zero.1 h3).symm
  · intro h
    ext a
    rw [redMat_mulVec, sub_mulVec, one_mulVec, h, sub_self]; rfl

/-- A vector or a form on `ℤ ^ n`, extended by `0` in the first place. -/
def ext0 (y : Fin ν → Fin n → ℤ) (i : Fin ν) : Fin (n + 1) → ℤ := Fin.cons 0 (y i)

section split

variable {r : Type} [Fintype r] [DecidableEq r] {U V : Matrix (Fin n) (Fin n) ℤ}
  {e : Fin n ≃ r ⊕ Fin ν} {C : Matrix r r ℤ}

omit [Fintype r] [DecidableEq r] in
theorem mulVec_rightVec {A : Matrix (Fin n) (Fin n) ℤ} (h : IsSplit A U V e C) (hU : IsUnit U.det)
    (i : Fin ν) : A *ᵥ rightVec V e i = 0 := by
  have h1 : U *ᵥ (A *ᵥ rightVec V e i) = 0 := by
    ext a
    have h2 := congrFun (congrFun h (e a)) (Sum.inr i)
    rw [submatrix_apply, Equiv.symm_apply_apply] at h2
    rw [mulVec_mulVec]
    refine Eq.trans (?_ : _ = (U * A * V) a (e.symm (Sum.inr i))) (h2.trans ?_)
    · rfl
    · rcases e a with b | b <;> rfl
  have h3 := congrArg (U⁻¹ *ᵥ ·) h1
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul U hU, Matrix.one_mul,
    mulVec_zero] using h3

/-- The determinant of a choice with `ν` pairs is the top coefficient of the product of its pairs. -/
theorem choiceDet_eq (w : BraidWord (n + 1)) (h : IsSplit (redMat w) U V e C) (hU : IsUnit U.det)
    (L : List (Pair (n + 1))) (hL : L.length = ν) :
    U.det * V.det * choiceDet w L =
      C.det * Top (ext0 (leftVec U e)) (ext0 (rightVec V e)) (pairsElt L) := by
  subst hL
  obtain ⟨T, hT, hc⟩ := one_sub_choice w L
  have hdet : T.det = 1 := by
    have := congrArg det hT
    rwa [det_mul, det_upMat, mul_one, det_one] at this
  rw [choiceDet, hc, det_add_of_split h, top_pairsElt _ _ L rfl, mul_assoc]
  have h1 : (of fun i j => (T * rowMat w L) i ⬝ᵥ rightVec V e j) =
      T * of fun i j => (L.get i).2 ⬝ᵥ ext0 (rightVec V e) j := by
    ext i j
    have h2 : ∀ k, rowMat w L k ⬝ᵥ rightVec V e j = (L.get k).2 ⬝ᵥ ext0 (rightVec V e) j := by
      intro k
      have h3 := (redMat_mulVec_eq_zero w _).1 (mulVec_rightVec h hU j)
      have h4 : rowMat w L k ⬝ᵥ rightVec V e j =
          ((L.get k).2 ᵥ* burauInt w) ⬝ᵥ (Fin.cons 0 (rightVec V e j) : Fin (n + 1) → ℤ) := by
        simp only [dotProduct, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, mul_zero,
          zero_add]
        rfl
      rw [h4, ← dotProduct_mulVec, h3]; rfl
    simp only [of_apply, Matrix.mul_apply, ← h2]
    simp only [dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, det_mul, hdet, one_mul]
  congr 3
  ext i j
  simp [ext0, dotProduct, Fin.sum_univ_succ, colMat, fMat]

/-- **Theorem A for `closedSeries`, with the exact sign.** -/
theorem closedSeries_even (w : BraidWord (n + 1)) {j : ℕ} {e : Fin n ≃ r ⊕ Fin (2 * j)}
    (h : IsSplit (redMat w) U V e C) (hU : IsUnit U.det) (hV : IsUnit V.det) :
    (∀ i < j, coeff i (closedSeries w) = 0) ∧
    U.det * V.det * (j.factorial * coeff j (closedSeries w)) =
      C.det * Top (ext0 (leftVec U e)) (ext0 (rightVec V e)) (tensorQ w ^ j) := by
  have hb : ∀ q, n < q + 2 * j → minorIdeal (redMat w) q = ⊥ := fun q => minorIdeal_eq_bot h hU hV
  have hn : 2 * j ≤ n := by
    have := Fintype.card_congr e; simp at this; omega
  refine ⟨fun i hi => coeff_closedSeries_eq_zero w hn hb (by omega), ?_⟩
  rw [coeff_closedSeries_even w hn hb, tensorQ_pow, map_nsmul, nsmul_eq_mul, choiceSum, map_list_sum,
    List.map_map, mul_left_comm, mul_left_comm C.det]
  congr 1
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  split_ifs with hl
  · rw [map_smul, smul_eq_mul, mul_left_comm, choiceDet_eq w h hU _ hl]; ring
  · simp

end split

end JonesFitting
