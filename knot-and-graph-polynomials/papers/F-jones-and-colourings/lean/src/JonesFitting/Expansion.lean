import JonesFitting.Minors
import JonesFitting.Fock
import JonesFitting.CutTrace
import TauCeti.KnotTheory.Burau.Basic

/-!
# A braid acts through its Burau matrix up to corrections of small rank

`x = 1 + t`. A braid acts on spin states as a combination of terms `x ^ k` times the exterior power
of a matrix `X`, where `X` differs from the integer Burau matrix at `t = -1` by a multiple of `x`
and at most `2 k` matrices of rank one. This is the count behind the number `2 j` in the theorem.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- An integer matrix with its entries read in `R`. -/
def toR (R : Type*) [CommRing R] (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) R :=
  B.map (Int.castRingHom R)

/-- `X` equals the integer matrix `B` up to a multiple of `x` and at most `2 k` matrices of rank
one. -/
def Near (x : R) (B : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (X : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : Matrix (Fin n) (Fin n) R) (u v : ι → Fin n → R),
    Fintype.card ι ≤ 2 * k ∧ X = toR R B + x • Y + ∑ i, vecMulVec (u i) (v i)

theorem Near.mul {x : R} {B B' : Matrix (Fin n) (Fin n) ℤ} {k k' : ℕ}
    {X X' : Matrix (Fin n) (Fin n) R} (h : Near x B k X) (h' : Near x B' k' X') :
    Near x (B * B') (k + k') (X * X') := by
  obtain ⟨ι, _, Y, u, v, hc, hX⟩ := h
  obtain ⟨ι', _, Y', u', v', hc', hX'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, toR R B * Y' + Y * (toR R B' + x • Y'),
    Sum.elim u fun i => (toR R B + x • Y) *ᵥ u' i, Sum.elim (fun i => v i ᵥ* X') v', ?_, ?_⟩
  · rw [Fintype.card_sum]; omega
  · have hB : toR R (B * B') = toR R B * toR R B' := Matrix.map_mul
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← vecMulVec_mul, ← mul_vecMulVec, ← Finset.sum_mul,
      ← Finset.mul_sum]
    set P := ∑ i, vecMulVec (u i) (v i)
    set P' := ∑ i, vecMulVec (u' i) (v' i)
    have e : X * X' = (toR R B + x • Y) * (toR R B' + x • Y') + P * X' +
        (toR R B + x • Y) * P' := by
      conv_lhs => rw [hX, add_mul]
      conv_lhs => enter [1]; rw [hX', mul_add]
      abel
    rw [e, hB]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    abel

variable (a : Rˣ)

/-- The diagonal matrix `s ^ l`, with `s = a⁻²`, that makes the Burau matrices symmetric. -/
def gauge (n : ℕ) : Matrix (Fin n) (Fin n) R := diagonal fun l => ((a⁻¹ ^ 2) ^ (l : ℕ) : Rˣ)

def gaugeInv (n : ℕ) : Matrix (Fin n) (Fin n) R := diagonal fun l => ((a ^ 2) ^ (l : ℕ) : Rˣ)

theorem gaugeInv_mul_gauge : gaugeInv a n * gauge a n = 1 := by
  rw [gauge, gaugeInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext l
  rw [← Units.val_mul, ← mul_pow, ← mul_pow, mul_inv_cancel, one_pow, one_pow, Units.val_one]

theorem gauge_mul_gaugeInv : gauge a n * gaugeInv a n = 1 :=
  mul_eq_one_comm.1 (gaugeInv_mul_gauge a)

/-- Conjugation by the diagonal matrix. -/
def conj (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  gauge a n * X * gaugeInv a n

theorem conj_mul (X Y : Matrix (Fin n) (Fin n) R) : conj a (X * Y) = conj a X * conj a Y := by
  calc conj a (X * Y) = gauge a n * X * 1 * Y * gaugeInv a n := by simp [conj, mul_assoc]
    _ = _ := by rw [← gaugeInv_mul_gauge a]; simp only [conj, mul_assoc]

theorem conj_one : conj a (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [conj, mul_one, gauge_mul_gaugeInv]

/-- `x = 1 + t` with `t = a⁻⁴`. -/
def xOf : R := 1 + ((a⁻¹ ^ 4 : Rˣ) : R)

/-- The span of the allowed terms: `x ^ k` times the exterior power of a matrix near `B`. -/
noncomputable def terms (B : Matrix (Fin n) (Fin n) ℤ) :
    Submodule R (Matrix (Fin n → Bool) (Fin n → Bool) R) :=
  Submodule.span R {Z | ∃ k X, Near (xOf a) B k X ∧ Z = xOf a ^ k • lam (conj a X)}

theorem terms_mul {B B' : Matrix (Fin n) (Fin n) ℤ} {Z Z' : Matrix (Fin n → Bool) (Fin n → Bool) R}
    (h : Z ∈ terms a B) (h' : Z' ∈ terms a B') : Z * Z' ∈ terms a (B * B') := by
  have := Submodule.mul_mem_mul h h'
  rw [terms, terms, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨k, X, hX, rfl⟩, _, ⟨k', X', hX', rfl⟩, rfl⟩
  refine ⟨k + k', X * X', hX.mul hX', ?_⟩
  simp only [smul_mul_smul_comm, ← lam_mul, ← conj_mul, pow_add]

theorem one_mem_terms : (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) ∈ terms a 1 := by
  refine Submodule.subset_span ⟨0, 1, ⟨Empty, inferInstance, 0, Empty.elim, Empty.elim, by simp, ?_⟩, ?_⟩
  · simp [toR]
  · simp [conj_one, lam_one]

/-! ### One crossing -/

theorem conj_blk {j k : Fin n} (h : (k : ℕ) = j + 1) (p p' r r' : R) :
    conj a (blk j k p p' r r') =
      blk j k p (((a ^ 2 : Rˣ) : R) * p') (((a⁻¹ ^ 2 : Rˣ) : R) * r) r' := by
  have hjk : j ≠ k := by rintro rfl; omega
  have hu : ∀ m : ℕ, (((a⁻¹ ^ 2) ^ m : Rˣ) : R) * (((a ^ 2) ^ m : Rˣ) : R) = 1 := fun m => by
    rw [← Units.val_mul, ← mul_pow, ← mul_pow, inv_mul_cancel, one_pow, one_pow, Units.val_one]
  have hs : ∀ (z : Rˣ) (m : ℕ), ((z ^ (m + 1) : Rˣ) : R) = ((z ^ m : Rˣ) : R) * z := fun z m => by
    rw [pow_succ, Units.val_mul]
  ext b c
  rw [conj, gauge, gaugeInv, mul_diagonal, diagonal_mul]
  simp only [blk, of_apply]
  by_cases hc : c = j
  · subst hc
    by_cases hb : b = c
    · subst hb; simp only [ite_true]; linear_combination p * hu b
    · by_cases hb' : b = k
      · subst hb'
        simp only [ite_true, hb, ite_false, h, hs (a⁻¹ ^ 2)]
        linear_combination (((a⁻¹ ^ 2 : Rˣ) : R)) * r * hu c
      · simp [hb, hb']
  · by_cases hc' : c = k
    · subst hc'
      by_cases hb : b = j
      · subst hb
        simp only [ite_true, hc, ite_false, h, hs (a ^ 2)]
        linear_combination (((a ^ 2 : Rˣ) : R)) * p' * hu b
      · by_cases hb' : b = c
        · subst hb'; simp only [ite_true, hb, ite_false]; linear_combination r' * hu b
        · simp [hb, hb', hc]
    · by_cases hb : b = c
      · subst hb; simp only [ite_true, hc, hc', ite_false]; linear_combination hu b
      · simp [hb, hc, hc']

/-- The zero block differs from any block matrix by two matrices of rank one. -/
theorem near_blk_zero {j k : Fin n} (hjk : j ≠ k) (x : R) (p p' r r' : ℤ) :
    Near x (blk j k p p' r r') 1 (blk j k 0 0 0 0) := by
  refine ⟨Bool, inferInstance, 0, fun i => Pi.single (if i then j else k) 1,
    fun i => -(toR R (blk j k p p' r r') (if i then j else k)), by simp, ?_⟩
  ext b c
  rw [Fintype.sum_bool]
  simp only [toR, blk, Matrix.add_apply, vecMulVec_apply, Pi.neg_apply, map_apply, of_apply,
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

theorem near_blk {j k : Fin n} (hjk : j ≠ k) (x : R) (p p' r r' : ℤ) (y y' z z' : R) :
    Near x (blk j k p p' r r') 0
      (blk j k (p + x * y) (p' + x * y') (r + x * z) (r' + x * z')) := by
  refine ⟨Empty, inferInstance, Matrix.of fun b c =>
      if c = j then (if b = j then y else if b = k then z else 0)
      else if c = k then (if b = j then y' else if b = k then z' else 0) else 0,
    Empty.elim, Empty.elim, by simp, ?_⟩
  ext b c
  simp only [toR, blk, Matrix.add_apply, map_apply, of_apply, Matrix.smul_apply,
    smul_eq_mul, univ_eq_empty, sum_empty, Matrix.zero_apply, add_zero]
  by_cases hc : c = j
  · subst hc; by_cases hb : b = c
    · simp [hb]
    · by_cases hb' : b = k <;> simp [hb, hb', hjk.symm]
  · by_cases hc' : c = k
    · subst hc'; by_cases hb : b = j
      · simp [hb, hc]
      · by_cases hb' : b = c <;> simp [hb, hb', hc]
    · by_cases hb : b = c <;> simp [hb, hc, hc']

/-- A positive crossing. The integer block is the rule `(c, d) ↦ (2c - d, c)` of Fox colourings. -/
theorem positive_mem_terms {j k : Fin n} (h : (k : ℕ) = j + 1) :
    (a : R) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) +
      ((a⁻¹ : Rˣ) : R) • spinGenerator (a ^ 2) j k ∈ terms a (blk j k 2 (-1) 1 0) := by
  have hjk : j ≠ k := by rintro rfl; omega
  set b : R := ((a⁻¹ : Rˣ) : R) with hb
  have hab : (a : R) * b = 1 := a.mul_inv
  have hx : xOf a = 1 + b ^ 4 := by simp [xOf, hb]
  have hq : ((a ^ 2 : Rˣ) : R) = (a : R) ^ 2 := by simp
  have hq' : (((a ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = b ^ 2 := by rw [← inv_pow]; simp [hb]
  have hs : ((a⁻¹ ^ 2 : Rˣ) : R) = b ^ 2 := by simp [hb]
  have h4 : (a : R) ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, hab, one_pow]
  have h2 : (a : R) ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have key := one_add_smul_spinGenerator (a ^ 2) h (b ^ 2) (-b ^ 4) (1 - (a : R) ^ 4) (-(a : R) ^ 2)
    (-(a : R) ^ 2) 0 (by rw [hq']; linear_combination h4)
    (by linear_combination b ^ 2 * h2) (by linear_combination b ^ 2 * h2)
    (by rw [hq]; linear_combination h2) (by linear_combination h4)
  have e : (a : R) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) + b • spinGenerator (a ^ 2) j k =
      ((a : R) * -b ^ 4) • (xOf a ^ 0 • lam (conj a (blk j k
        (((2 : ℤ) : R) + xOf a * -(a : R) ^ 4) (((-1 : ℤ) : R) + xOf a * 0)
        (((1 : ℤ) : R) + xOf a * -(a : R) ^ 4) (((0 : ℤ) : R) + xOf a * 0)))) +
      (a : R) • (xOf a ^ 1 • lam (conj a (blk j k 0 0 0 0))) := by
    have e1 : (a : R) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) + b • spinGenerator (a ^ 2) j k =
        (a : R) • (1 + b ^ 2 • spinGenerator (a ^ 2) j k) := by
      rw [smul_add, smul_smul]; congr 2; linear_combination -b * hab
    rw [e1, key, conj_blk a h, conj_blk a h, hx, hq, hs]
    have e2 : blk j k (((2 : ℤ) : R) + (1 + b ^ 4) * -(a : R) ^ 4)
        ((a : R) ^ 2 * (((-1 : ℤ) : R) + (1 + b ^ 4) * 0))
        (b ^ 2 * (((1 : ℤ) : R) + (1 + b ^ 4) * -(a : R) ^ 4)) (((0 : ℤ) : R) + (1 + b ^ 4) * 0) =
        blk j k (1 - (a : R) ^ 4) (-(a : R) ^ 2) (-(a : R) ^ 2) 0 := by
      push_cast
      congr 1
      · linear_combination -h4
      · ring
      · linear_combination (-b ^ 2) * h4 - (a : R) ^ 2 * h2
      · ring
    rw [e2]
    simp only [mul_zero, smul_add, smul_smul, pow_zero, pow_one, one_smul]
    congr 2; ring
  rw [e]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨0, _, near_blk hjk _ 2 (-1) 1 0 _ _ _ _, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, _, near_blk_zero hjk _ 2 (-1) 1 0, rfl⟩))

/-- A negative crossing. The integer block is the inverse rule `(c, d) ↦ (d, 2d - c)`. -/
theorem negative_mem_terms {j k : Fin n} (h : (k : ℕ) = j + 1) :
    ((a⁻¹ : Rˣ) : R) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) +
      (a : R) • spinGenerator (a ^ 2) j k ∈ terms a (blk j k 0 1 (-1) 2) := by
  have hjk : j ≠ k := by rintro rfl; omega
  set b : R := ((a⁻¹ : Rˣ) : R) with hb
  have hab : (a : R) * b = 1 := a.mul_inv
  have hx : xOf a = 1 + b ^ 4 := by simp [xOf, hb]
  have hq : ((a ^ 2 : Rˣ) : R) = (a : R) ^ 2 := by simp
  have hq' : (((a ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = b ^ 2 := by rw [← inv_pow]; simp [hb]
  have hs : ((a⁻¹ ^ 2 : Rˣ) : R) = b ^ 2 := by simp [hb]
  have h4 : (a : R) ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, hab, one_pow]
  have h2 : (a : R) ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have key := one_add_smul_spinGenerator (a ^ 2) h ((a : R) ^ 2) (-(a : R) ^ 4) 0 (-b ^ 2)
    (-b ^ 2) (1 - b ^ 4) (by rw [hq']; linear_combination h2)
    (by linear_combination (a : R) ^ 2 * h2) (by linear_combination (a : R) ^ 2 * h2)
    (by rw [hq]; linear_combination h4) (by linear_combination h4)
  have e : b • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) + (a : R) • spinGenerator (a ^ 2) j k =
      (b * -(a : R) ^ 4) • (xOf a ^ 0 • lam (conj a (blk j k
        (((0 : ℤ) : R) + xOf a * 0) (((1 : ℤ) : R) + xOf a * -1)
        (((-1 : ℤ) : R) + xOf a * 0) (((2 : ℤ) : R) + xOf a * -1)))) +
      (b * (a : R) ^ 4) • (xOf a ^ 1 • lam (conj a (blk j k 0 0 0 0))) := by
    have e1 : b • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) + (a : R) • spinGenerator (a ^ 2) j k =
        b • (1 + (a : R) ^ 2 • spinGenerator (a ^ 2) j k) := by
      rw [smul_add, smul_smul]; congr 2; linear_combination -(a : R) * hab
    rw [e1, key, conj_blk a h, conj_blk a h, hx, hq, hs]
    have e2 : blk j k (((0 : ℤ) : R) + (1 + b ^ 4) * 0)
        ((a : R) ^ 2 * (((1 : ℤ) : R) + (1 + b ^ 4) * -1))
        (b ^ 2 * (((-1 : ℤ) : R) + (1 + b ^ 4) * 0)) (((2 : ℤ) : R) + (1 + b ^ 4) * -1) =
        blk j k 0 (-b ^ 2) (-b ^ 2) (1 - b ^ 4) := by
      push_cast
      congr 1
      · ring
      · linear_combination (-b ^ 2) * h2
      · ring
      · ring
    rw [e2]
    simp only [mul_zero, smul_add, smul_smul, pow_zero, pow_one, one_smul]
    congr 2; linear_combination -b * h4
  rw [e]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨0, _, near_blk hjk _ 0 1 (-1) 2 _ _ _ _, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, _, near_blk_zero hjk _ 0 1 (-1) 2, rfl⟩))

end JonesFitting
