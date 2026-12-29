import Weighted.TraceFormula
import JonesFitting.Minors
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# The coefficients of the trace of a weighted word

Lemma 8.4 of paper I. `R` is any commutative ring, the operators live over `R⟦x⟧`, and `t = x - 1`.
The word is a list of letters `(i, g)` with `g` a power series, and it acts by the product of the
operators `1 + g h_i`. The coefficient of `x ^ j` in its trace is a combination of minors of size
`n - 2 j` of `M`, where `M` is `1 - B` without its first row and column and `B` is the value at
`x = 0` of the product of the matrices `b_{i,g}`.
-/

open Matrix Finset JonesFitting PowerSeries

namespace Weighted

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `Z` equals the matrix `B` over `R` up to a multiple of `x` and at most `2 k` matrices of rank
one. -/
def Near (B : Matrix (Fin n) (Fin n) R) (k : ℕ) (Z : Matrix (Fin n) (Fin n) R⟦X⟧) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : Matrix (Fin n) (Fin n) R⟦X⟧) (u v : ι → Fin n → R⟦X⟧),
    Fintype.card ι ≤ 2 * k ∧ Z = B.map (C (R := R)) + (X : R⟦X⟧) • Y + ∑ i, vecMulVec (u i) (v i)

theorem Near.mul {B B' : Matrix (Fin n) (Fin n) R} {k k' : ℕ}
    {Z Z' : Matrix (Fin n) (Fin n) R⟦X⟧} (h : Near B k Z) (h' : Near B' k' Z') :
    Near (B * B') (k + k') (Z * Z') := by
  obtain ⟨ι, _, Y, u, v, hc, hX⟩ := h
  obtain ⟨ι', _, Y', u', v', hc', hX'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, B.map (C (R := R)) * Y' + Y * (B'.map (C (R := R)) + (X : R⟦X⟧) • Y'),
    Sum.elim u fun i => (B.map (C (R := R)) + (X : R⟦X⟧) • Y) *ᵥ u' i,
    Sum.elim (fun i => v i ᵥ* Z') v', ?_, ?_⟩
  · rw [Fintype.card_sum]; omega
  · have hB : (B * B').map (C (R := R)) = B.map (C (R := R)) * B'.map (C (R := R)) := Matrix.map_mul
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← vecMulVec_mul, ← mul_vecMulVec, ← Finset.sum_mul,
      ← Finset.mul_sum]
    set P := ∑ i, vecMulVec (u i) (v i)
    set P' := ∑ i, vecMulVec (u' i) (v' i)
    have e : Z * Z' = (B.map (C (R := R)) + (X : R⟦X⟧) • Y) * (B'.map (C (R := R)) + (X : R⟦X⟧) • Y') +
        P * Z' + (B.map (C (R := R)) + (X : R⟦X⟧) • Y) * P' := by
      conv_lhs => rw [hX, add_mul]
      conv_lhs => enter [1]; rw [hX', mul_add]
      abel
    rw [e, hB]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    abel

/-- The span of the allowed terms: `x ^ k` times the exterior power of a matrix near `B`. -/
noncomputable def terms (B : Matrix (Fin n) (Fin n) R) :
    Submodule R⟦X⟧ (Matrix (Fin n → Bool) (Fin n → Bool) R⟦X⟧) :=
  Submodule.span R⟦X⟧ {W | ∃ k Z, Near B k Z ∧ W = (X : R⟦X⟧) ^ k • lam Z}

theorem terms_mul {B B' : Matrix (Fin n) (Fin n) R}
    {W W' : Matrix (Fin n → Bool) (Fin n → Bool) R⟦X⟧}
    (h : W ∈ terms B) (h' : W' ∈ terms B') : W * W' ∈ terms (B * B') := by
  have := Submodule.mul_mem_mul h h'
  rw [terms, terms, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨k, Z, hZ, rfl⟩, _, ⟨k', Z', hZ', rfl⟩, rfl⟩
  refine ⟨k + k', Z * Z', hZ.mul hZ', ?_⟩
  simp only [smul_mul_smul_comm, ← lam_mul, pow_add]

theorem one_mem_terms : (1 : Matrix (Fin n → Bool) (Fin n → Bool) R⟦X⟧) ∈ terms (1 : Matrix (Fin n) (Fin n) R) := by
  refine Submodule.subset_span
    ⟨0, 1, ⟨Empty, inferInstance, 0, Empty.elim, Empty.elim, by simp, ?_⟩, ?_⟩
  · simp
  · simp [lam_one]

/-- The zero block differs from any block matrix by two matrices of rank one. -/
theorem near_blk_zero {j k : Fin n} (hjk : j ≠ k) (p p' r r' : R) :
    Near (blk j k p p' r r') 1 (blk j k 0 0 0 0) := by
  refine ⟨Bool, inferInstance, 0, fun i => Pi.single (if i then j else k) 1,
    fun i => -((blk j k p p' r r').map (C (R := R)) (if i then j else k)), by simp, ?_⟩
  ext1 b c
  rw [Fintype.sum_bool]
  simp only [blk, Matrix.add_apply, vecMulVec_apply, Pi.neg_apply, map_apply, of_apply,
    smul_zero, add_zero, ite_true, Bool.false_eq_true, ite_false, Pi.single_apply]
  by_cases hb : b = j
  · subst hb; simp +contextual [hjk, eq_comm]
  · by_cases hb' : b = k
    · subst hb'; simp +contextual [hb, eq_comm]
    · by_cases hc : c = j
      · subst hc; simp [hb, hb']
      · by_cases hc' : c = k
        · subst hc'; simp [hb, hb', hc]
        · by_cases hbc : b = c <;> simp [hb, hb', hc, hc', hbc]

theorem exists_eq_C_add_X_mul (p : R⟦X⟧) : ∃ y, p = C (constantCoeff p) + X * y := by
  have : (X : R⟦X⟧) ∣ p - C (constantCoeff p) := by rw [X_dvd_iff]; simp
  obtain ⟨y, hy⟩ := this
  exact ⟨y, by rw [← hy]; ring⟩

theorem near_blk {j k : Fin n} (hjk : j ≠ k) (p p' r r' : R⟦X⟧) :
    Near (blk j k (constantCoeff p) (constantCoeff p') (constantCoeff r) (constantCoeff r')) 0
      (blk j k p p' r r') := by
  obtain ⟨y, hy⟩ := exists_eq_C_add_X_mul p
  obtain ⟨y', hy'⟩ := exists_eq_C_add_X_mul p'
  obtain ⟨z, hz⟩ := exists_eq_C_add_X_mul r
  obtain ⟨z', hz'⟩ := exists_eq_C_add_X_mul r'
  refine ⟨Empty, inferInstance, Matrix.of fun b c =>
      if c = j then (if b = j then y else if b = k then z else 0)
      else if c = k then (if b = j then y' else if b = k then z' else 0) else 0,
    Empty.elim, Empty.elim, by simp, ?_⟩
  ext1 b c
  simp only [blk, Matrix.add_apply, map_apply, of_apply, Matrix.smul_apply,
    smul_eq_mul, univ_eq_empty, sum_empty, Matrix.zero_apply, add_zero]
  by_cases hc : c = j
  · subst hc; by_cases hb : b = c
    · simp [hb, ← hy]
    · by_cases hb' : b = k <;> simp [hb, hb', hjk.symm, ← hz]
  · by_cases hc' : c = k
    · subst hc'; by_cases hb : b = j
      · simp [hb, hc, ← hy']
      · by_cases hb' : b = c <;> simp [hb, hb', hc, ← hz']
    · by_cases hb : b = c <;> simp [hb, hc, hc']

/-- One letter `1 + g h_i` is a combination of allowed terms, for any power series `g`. -/
theorem letter_mem_terms (g : R⟦X⟧) {j k : Fin n} (h : (k : ℕ) = j + 1) :
    1 + g • hop (X - 1 : R⟦X⟧) j k ∈ terms (bMat (-1) (constantCoeff g) j k) := by
  have hjk : j ≠ k := by rintro rfl; omega
  have hu : IsUnit (1 + g * (1 + (X - 1)) : R⟦X⟧) := by
    rw [isUnit_iff_constantCoeff]; simp
  obtain ⟨ν, hν⟩ := hu.exists_right_inv
  have hν0 : constantCoeff ν = 1 := by simpa using congrArg constantCoeff hν
  rw [one_add_smul_hop _ g ν h hν]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨0, blk j k (ν * (1 + g * (X - 1))) (ν * g) (ν * (g * (X - 1))) (ν * (1 + g)), ?_, ?_⟩)) ?_
  · have := near_blk hjk (ν * (1 + g * (X - 1))) (ν * g) (ν * (g * (X - 1))) (ν * (1 + g))
    simpa [hν0, bMat] using this
  · simp
  · have e : (1 - (1 + g * (1 + (X - 1))) : R⟦X⟧) • lam (blk j k (0 : R⟦X⟧) 0 0 0) =
        (-g) • ((X : R⟦X⟧) ^ 1 • lam (blk j k (0 : R⟦X⟧) 0 0 0)) := by
      rw [smul_smul]; congr 1; ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, _, near_blk_zero hjk _ _ _ _, rfl⟩)

/-- The product of the operators `1 + g h_i` over a list of letters `(i, g)`. -/
def wordOp {A : Type*} [CommRing A] (t : A) (L : List (Fin n × A)) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A :=
  (L.map fun l => 1 + l.2 • hop t l.1.castSucc l.1.succ).prod

/-- The matrix `B` of the paper: the product of the maps `y ↦ y + g(0) (y_{i+1} - y_i) ω_i`, that is
the value at `x = 0` of the product of the maps `b_{i,g}`. -/
def wordB (L : List (Fin n × R⟦X⟧)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (L.map fun l => bMat (-1) (constantCoeff l.2) l.1.castSucc l.1.succ).prod

/-- The matrix `M` of the paper: `1 - B` without its first row and first column. -/
def wordM (L : List (Fin n × R⟦X⟧)) : Matrix (Fin n) (Fin n) R :=
  (1 - wordB L).submatrix Fin.succ Fin.succ

theorem wordOp_mem_terms (L : List (Fin n × R⟦X⟧)) :
    wordOp (X - 1 : R⟦X⟧) L ∈ terms (wordB L) := by
  induction L with
  | nil => exact one_mem_terms
  | cons l L ih =>
    rw [wordOp, wordB, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact terms_mul (letter_mem_terms _ (by simp)) ih

/-! ### The trace of one term -/

/-- The trace of an exterior power is a determinant of size `n`: the first place is removed. -/
theorem tr_lam {A : Type*} [CommRing A] (t : A) (c : Matrix (Fin (n + 1)) (Fin (n + 1)) A) :
    tr t (lam c) = (1 + t • c.submatrix Fin.succ Fin.succ).det := by
  rw [tr_eq_trace, trace_lam, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have h0 : (1 + diagonal (wt t) * c : Matrix (Fin (n + 1)) (Fin (n + 1)) A) 0 0 = 1 := by simp [wt, diagonal_mul]
    rw [h0]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    ext i j
    simp [wt, diagonal_mul, Matrix.one_apply, Fin.succAbove_zero, Fin.succ_ne_zero]
  · intro i _
    have : (1 + diagonal (wt t) * c : Matrix (Fin (n + 1)) (Fin (n + 1)) A) 0 i.succ = 0 := by
      simp [wt, diagonal_mul, Matrix.one_apply, (Fin.succ_ne_zero i).symm]
    rw [this]; ring

theorem det_near_mem {B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {k : ℕ}
    {Z : Matrix (Fin (n + 1)) (Fin (n + 1)) R⟦X⟧} (h : Near B k Z) :
    tr (X - 1 : R⟦X⟧) (lam Z) ∈
      mixedIdeal (X : R⟦X⟧) (((1 - B).submatrix Fin.succ Fin.succ).map (C (R := R))) (n - 2 * k) := by
  obtain ⟨ι, _, Y, u, v, hc, hX⟩ := h
  have e : 1 + (X - 1 : R⟦X⟧) • Z.submatrix Fin.succ Fin.succ =
      ((1 - B).submatrix Fin.succ Fin.succ).map (C (R := R)) +
        (X : R⟦X⟧) • (Z - Y).submatrix Fin.succ Fin.succ +
        ∑ i, vecMulVec (fun b : Fin n => -u i b.succ) (fun b : Fin n => v i b.succ) := by
    ext1 b c
    have hZ := congrFun (congrFun hX b.succ) c.succ
    simp only [Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      map_apply] at hZ
    simp only [Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      map_apply, submatrix_apply, Matrix.sub_apply, map_sub, neg_mul, Finset.sum_neg_distrib]
    have h1 : (C (R := R)) ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) b.succ c.succ) =
        (1 : Matrix (Fin n) (Fin n) R⟦X⟧) b c := by
      by_cases hb : b = c <;> simp [Matrix.one_apply, hb]
    rw [h1]
    linear_combination -hZ
  rw [tr_lam, e]
  refine (?_ : mixedIdeal _ _ _ ≤ mixedIdeal _ _ _) (det_mem_mixedIdeal _ _ _ _ _)
  exact iSup_mono fun l => Ideal.mul_mono_right (minorIdeal_antitone _ (by omega))

/-- The ideal generated by the products of `x ^ j` with the minors of size `n - 2 j` of a matrix
over `R`. -/
noncomputable def target (M : Matrix (Fin n) (Fin n) R) : Ideal R⟦X⟧ :=
  ⨆ j : ℕ, Ideal.span {(X : R⟦X⟧) ^ j} * (minorIdeal M (n - 2 * j)).map (C (R := R))

theorem minorIdeal_map_le {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (q : ℕ) : minorIdeal (M.map f) q ≤ (minorIdeal M q).map f := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, s, rfl⟩
  have : ((M.map f).submatrix r s).det = f (M.submatrix r s).det := by
    rw [RingHom.map_det]; rfl
  rw [this]
  exact Ideal.mem_map_of_mem _ (minor_mem M r s)

theorem tr_mem_target {B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {W : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R⟦X⟧} (hW : W ∈ terms B) :
    tr (X - 1 : R⟦X⟧) W ∈ target ((1 - B).submatrix Fin.succ Fin.succ) := by
  induction hW using Submodule.span_induction with
  | mem W h =>
    obtain ⟨k, Z, hZ, rfl⟩ := h
    rw [tr_smul]
    have h1 := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self ((X : R⟦X⟧) ^ k)) (det_near_mem hZ)
    refine (?_ : Ideal.span {(X : R⟦X⟧) ^ k} * mixedIdeal _ _ _ ≤ _) h1
    rw [mixedIdeal, Ideal.mul_iSup]
    refine iSup_le fun l => ?_
    rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← pow_add]
    refine le_trans (Ideal.mul_mono_right ?_) (le_iSup (fun j => Ideal.span {(X : R⟦X⟧) ^ j} *
      (minorIdeal ((1 - B).submatrix Fin.succ Fin.succ) (n - 2 * j)).map (C (R := R))) (k + l))
    exact (minorIdeal_antitone _ (by omega)).trans (minorIdeal_map_le _ _ _)
  | zero => simp [tr_zero]
  | add x y _ _ hx hy => rw [tr_add]; exact Ideal.add_mem _ hx hy
  | smul r x _ hx => rw [tr_smul]; exact Ideal.mul_mem_left _ _ hx

/-- For an increasing sequence of ideals `D j` of `R`, the power series whose coefficient of `x ^ j`
lies in `D j` for every `j` form an ideal. -/
noncomputable def coeffIdeal (D : ℕ → Ideal R) (hD : Monotone D) : Ideal R⟦X⟧ where
  carrier := {f | ∀ j, coeff j f ∈ D j}
  add_mem' hf hg j := by rw [map_add]; exact Ideal.add_mem _ (hf j) (hg j)
  zero_mem' j := by simp
  smul_mem' g f hf j := by
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (hD ?_ (hf p.2))
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    omega

theorem monotone_minors (M : Matrix (Fin n) (Fin n) R) :
    Monotone fun j => minorIdeal M (n - 2 * j) :=
  fun _ _ h => minorIdeal_antitone M (by omega)

theorem target_le (M : Matrix (Fin n) (Fin n) R) : target M ≤ coeffIdeal _ (monotone_minors M) := by
  refine iSup_le fun j => Ideal.mul_le.2 fun f hf g hg => ?_
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [mul_assoc]
  refine Ideal.mul_mem_left _ _ ?_
  refine Submodule.span_induction (p := fun g _ => (X : R⟦X⟧) ^ j * g ∈
    coeffIdeal _ (monotone_minors M)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨d, hd, rfl⟩ i
    rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h
    · rw [mul_one, h]; exact hd
    · simp
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact Ideal.add_mem _ hx hy
  · intro r x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

/-- **Lemma 8.4 of the paper**: the coefficient of `x ^ j` in `tr(∏ (1 + g h_i))` lies in the ideal
generated by the minors of size `n - 2 j` of `M`. The paper has `n - 1` in place of `n`. -/
theorem coeff_tr_mem (L : List (Fin n × R⟦X⟧)) (j : ℕ) :
    coeff j (tr (X - 1 : R⟦X⟧) (wordOp (X - 1) L)) ∈ minorIdeal (wordM L) (n - 2 * j) :=
  target_le _ (tr_mem_target (wordOp_mem_terms L)) j

end Weighted
