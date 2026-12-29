import PaperB.Sign

/-!
# The function `χ` and the braid `u`

`UForm a g μ` says that the braid `g` acts on `M` as in the lemma of the paper about `u`:
`g v = v`, `g cup_1 = cup_1 + α v`, `g cup_2 = cup_2 + μ cup_1 + λ v`. Then `χ(g) = d μ`. Products add the
numbers `μ`, and conjugation by `σ₁` multiplies `μ` by `t`. The coefficient ring is any commutative
ring of characteristic 2 with a unit `a`.
-/

open TauCeti TauCeti.TemperleyLieb TauCeti.BraidGroup

namespace PaperB

variable {R : Type*} [CommRing R] (a : Rˣ)

/-- The matrix of a braid on `M`. -/
noncomputable def mat (g : BraidGroup 4) : Matrix (Fin 3) (Fin 3) R :=
  act3 (jonesDelta a) (jones 4 a g)

theorem mat_mul (g h : BraidGroup 4) : mat a (g * h) = mat a g * mat a h := by
  simp only [mat, map_mul, Units.val_mul]

theorem mat_one : mat a 1 = 1 := by simp only [mat, map_one, Units.val_one]

theorem mat_pos (i : Fin (4 - 1)) : mat a (sigma i) =
    (a : R) • 1 + ((a⁻¹ : Rˣ) : R) • mat3 (jonesDelta a) i := by
  rw [mat, jones_sigma, jonesUnit_val, crossing_def, map_add, map_smul, map_smul, map_one, act3_e]

theorem mat_neg (i : Fin (4 - 1)) : mat a (sigma i)⁻¹ =
    ((a⁻¹ : Rˣ) : R) • 1 + (a : R) • mat3 (jonesDelta a) i := by
  rw [mat, map_inv, jones_sigma, jonesUnit_inv_val, crossing_def, map_add, map_smul, map_smul,
    map_one, act3_e]

/-- The vectors `v`, `cup_1`, `cup_2` as columns, where `v = cup_1 + d cup_2 + t cup_3`. -/
def frame : Matrix (Fin 3) (Fin 3) R :=
  !![1, 1, 0; jonesDelta a, 0, 1; ((a⁻¹ : Rˣ) : R) ^ 4, 0, 0]

/-- The matrix with respect to `v`, `cup_1`, `cup_2`. -/
def upper (α μ l : R) : Matrix (Fin 3) (Fin 3) R := !![1, α, l; 0, 1, μ; 0, 0, 1]

/-- The braid `g` acts on `v`, `cup_1`, `cup_2` by an upper triangular matrix with the entry `μ`. -/
def UForm (g : BraidGroup 4) (μ : R) : Prop :=
  ∃ α l, mat a g * frame a = frame a * upper α μ l

theorem uform_one : UForm a 1 0 := by
  refine ⟨0, 0, ?_⟩
  have : (upper 0 0 0 : Matrix (Fin 3) (Fin 3) R) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper]
  rw [mat_one, this, one_mul, mul_one]

theorem upper_mul (α μ l α' μ' l' : R) :
    upper α μ l * upper α' μ' l' = upper (α + α') (μ + μ') (l' + α * μ' + l) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **`χ` is additive**, in terms of `μ`. -/
theorem UForm.mul {g h : BraidGroup 4} {μ ν : R} (hg : UForm a g μ) (hh : UForm a h ν) :
    UForm a (g * h) (μ + ν) := by
  obtain ⟨α, l, h1⟩ := hg
  obtain ⟨α', l', h2⟩ := hh
  exact ⟨_, _, by rw [mat_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc, upper_mul]⟩

variable [CharP R 2]

theorem delta_two : jonesDelta a = (a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2 := by
  rw [jonesDelta_def, CharTwo.neg_eq]

/-- The value of `χ`. -/
theorem UForm.chi {g : BraidGroup 4} {μ : R} (h : UForm a g μ) :
    chi a g = jonesDelta a * μ := by
  obtain ⟨α, l, h⟩ := h
  have h0 := two_zero (R := R)
  have e0 := congrFun (congrFun h 0) 2
  have e1 := congrFun (congrFun h 1) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, frame, upper] at e0 e1
  simp [-jonesDelta_def] at e0 e1
  change jonesDelta a * mat a g 0 1 + mat a g 1 1 - 1 = _
  rw [e0, e1]
  linear_combination (jonesDelta a * l) * h0

theorem frame_pos : mat a (sigma 0) * frame a = frame a *
    !![(a : R), 0, 0; 0, ((a⁻¹ : Rˣ) : R) ^ 3, ((a⁻¹ : Rˣ) : R); 0, 0, (a : R)] := by
  have h0 := two_zero (R := R)
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have hδ := delta_two a
  rw [mat_pos, frame]
  generalize jonesDelta a = δ at *
  generalize ((a⁻¹ : Rˣ) : R) = b at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> try ring
  · linear_combination (b * δ) * h0
  · rw [hδ]; linear_combination a * hab + a * h0

theorem frame_neg : mat a (sigma 0)⁻¹ * frame a = frame a *
    !![((a⁻¹ : Rˣ) : R), 0, 0; 0, (a : R) ^ 3, (a : R); 0, 0, ((a⁻¹ : Rˣ) : R)] := by
  have h0 := two_zero (R := R)
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have hδ := delta_two a
  rw [mat_neg, frame]
  generalize jonesDelta a = δ at *
  generalize ((a⁻¹ : Rˣ) : R) = b at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> try ring
  · linear_combination (a * δ) * h0
  · rw [hδ]; linear_combination b * hab + b * h0

/-- Conjugation by `σ₁` multiplies `μ` by `t`. -/
theorem conj_pos {g : BraidGroup 4} {μ : R} (h : UForm a g μ) :
    UForm a (sigma 0 * g * (sigma 0)⁻¹) (((a⁻¹ : Rˣ) : R) ^ 4 * μ) := by
  obtain ⟨α, l, h⟩ := h
  have h0 := two_zero (R := R)
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  refine ⟨(a : R) ^ 4 * α, l + (a : R) ^ 2 * α, ?_⟩
  rw [mat_mul, mat_mul, mul_assoc, frame_neg, mul_assoc, ← mul_assoc _ (frame a), h,
    mul_assoc (frame a), ← mul_assoc, frame_pos, mul_assoc]
  congr 1
  generalize ((a⁻¹ : Rˣ) : R) = b at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_three] <;> try ring
  · exact hab
  · linear_combination l * hab
  · linear_combination ((a * b) ^ 2 + a * b + 1) * hab
  · linear_combination (b ^ 2) * hab + b ^ 2 * h0
  · exact hab

/-- Conjugation by `σ₁⁻¹` divides `μ` by `t`. -/
theorem conj_neg {g : BraidGroup 4} {μ : R} (h : UForm a g μ) :
    UForm a ((sigma 0)⁻¹ * g * sigma 0) ((a : R) ^ 4 * μ) := by
  obtain ⟨α, l, h⟩ := h
  have h0 := two_zero (R := R)
  have hab : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := a.inv_mul
  refine ⟨((a⁻¹ : Rˣ) : R) ^ 4 * α, l + ((a⁻¹ : Rˣ) : R) ^ 2 * α, ?_⟩
  rw [mat_mul, mat_mul, mul_assoc, frame_pos, mul_assoc, ← mul_assoc _ (frame a), h,
    mul_assoc (frame a), ← mul_assoc, frame_neg, mul_assoc]
  congr 1
  generalize ((a⁻¹ : Rˣ) : R) = b at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_three] <;> try ring
  · exact hab
  · linear_combination l * hab
  · linear_combination ((b * a) ^ 2 + b * a + 1) * hab
  · linear_combination ((a : R) ^ 2) * hab + (a : R) ^ 2 * h0
  · exact hab

/-- The unit `t = A⁻⁴`. -/
def tUnit : Rˣ := a⁻¹ ^ 4

/-- **Conjugation by `σ₁ᵏ` multiplies `μ` by `tᵏ`.** -/
theorem conj_zpow {g : BraidGroup 4} {μ : R} (h : UForm a g μ) (k : ℤ) :
    UForm a (sigma 0 ^ k * g * sigma 0 ^ (-k)) (((tUnit a) ^ k : Rˣ) * μ) := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
    have h1 := conj_pos a ih
    convert h1 using 1
    · rw [show sigma (n := 4) 0 ^ ((k : ℤ) + 1) = sigma 0 * sigma 0 ^ (k : ℤ) by
          rw [← zpow_one_add]; congr 1; ring,
        show sigma (n := 4) 0 ^ (-((k : ℤ) + 1)) = sigma 0 ^ (-(k : ℤ)) * (sigma 0)⁻¹ by
          rw [← zpow_neg_one, ← zpow_add]; congr 1; ring]
      simp only [mul_assoc]
    · rw [zpow_add, zpow_one, Units.val_mul, tUnit]; push_cast; ring
  | pred k ih =>
    have h1 := conj_neg a ih
    convert h1 using 1
    · rw [show sigma (n := 4) 0 ^ (-(k : ℤ) - 1) = (sigma 0)⁻¹ * sigma 0 ^ (-(k : ℤ)) by
          rw [← zpow_neg_one, ← zpow_add]; congr 1; ring,
        show sigma (n := 4) 0 ^ (-(-(k : ℤ) - 1)) = sigma 0 ^ (-(-(k : ℤ))) * sigma 0 by
          rw [← zpow_add_one]; congr 1; ring]
      simp only [mul_assoc]
    · rw [zpow_sub, zpow_one, Units.val_mul, tUnit]
      have : (((a⁻¹ ^ 4 : Rˣ)⁻¹ : Rˣ) : R) = (a : R) ^ 4 := by
        rw [← inv_pow, inv_inv, Units.val_pow_eq_pow_val]
      rw [this]; ring

end PaperB
