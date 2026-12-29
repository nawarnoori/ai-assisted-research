import PaperB.Modules

/-!
# The bracket of the diagrams `K(n, β)`

`knotWord n w` is the closed word whose closure is the diagram `K(n, β)` of the paper, where `β` is the
braid of the word `w`. `bracket_knot` is the formula of the paper for its Kauffman bracket modulo 2.
`trace_knotWord` is a version that holds over every commutative ring, with signs.
-/

open TauCeti TauCeti.TemperleyLieb TauCeti.BraidGroup

namespace PaperB

/-- The letters of a braid word as crossings. -/
def crossWord {m : ℕ} (w : BraidWord m) : TangleWord m := w.map fun x => .cross x.1 x.2

/-- The part of the word that does not depend on `β`: the cap of `Φ(β)`, the twists `σ₁⁻ⁿ`, the clasp,
and the cups. The box of twists has been moved to the strands 3 and 4. -/
def restWord (n : ℕ) : TangleWord 4 :=
  .hook 1 :: .hook 0 :: (List.replicate n (.cross 2 (-1)) ++
    [.cross 1 1, .cross 1 1, .hook 2, .hook 1, .hook 0])

/-- The word of the diagram `K(n, β)`. -/
def knotWord (n : ℕ) (w : BraidWord 4) : TangleWord 4 := crossWord w ++ restWord n

section Traces

variable {R : Type*} [CommRing R] {δ : R} (q : Rˣ) (hq : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))

theorem tr2 : markovTrace q hq (e δ 0 : TemperleyLieb R δ 2) = δ := by
  have h := markovTrace_strandIncl_mul_e_last q hq (1 : TemperleyLieb R δ 1)
  rw [map_one, one_mul, markovTrace_one, pow_one] at h
  exact h

theorem tr3 : markovTrace q hq (e δ 1 * e δ 0 : TemperleyLieb R δ 3) = δ := by
  have h := markovTrace_strandIncl_mul_e_last q hq (e δ 0 : TemperleyLieb R δ 2)
  rw [strandIncl_e, tr2] at h
  rw [markovTrace_mul_comm]; exact h

theorem tr3' : markovTrace q hq (e δ 0 : TemperleyLieb R δ 3) = δ * δ := by
  have h := markovTrace_strandIncl q hq (e δ 0 : TemperleyLieb R δ 2)
  rw [strandIncl_e, tr2] at h; exact h

theorem tr_0 : markovTrace q hq (e δ 0 : TemperleyLieb R δ 4) = δ ^ 3 := by
  have h := markovTrace_strandIncl q hq (e δ 0 : TemperleyLieb R δ 3)
  rw [strandIncl_e, tr3'] at h
  rw [show δ ^ 3 = δ * (δ * δ) by ring]; exact h

theorem tr_10 : markovTrace q hq (e δ 1 * e δ 0 : TemperleyLieb R δ 4) = δ ^ 2 := by
  have h := markovTrace_strandIncl q hq (e δ 1 * e δ 0 : TemperleyLieb R δ 3)
  rw [map_mul, strandIncl_e, strandIncl_e, tr3] at h
  rw [pow_two]; exact h

theorem tr_02 : markovTrace q hq (e δ 0 * e δ 2 : TemperleyLieb R δ 4) = δ ^ 2 := by
  have h := markovTrace_strandIncl_mul_e_last q hq (e δ 0 : TemperleyLieb R δ 3)
  rw [strandIncl_e, tr3'] at h
  rw [pow_two]; exact h

theorem tr_102 : markovTrace q hq (e δ 1 * e δ 0 * e δ 2 : TemperleyLieb R δ 4) = δ := by
  have h := markovTrace_strandIncl_mul_e_last q hq (e δ 1 * e δ 0 : TemperleyLieb R δ 3)
  rw [map_mul TemperleyLieb.strandIncl, strandIncl_e, strandIncl_e, tr3] at h
  exact h

theorem tr_210 : markovTrace q hq (e δ 2 * e δ 1 * e δ 0 : TemperleyLieb R δ 4) = δ := by
  rw [mul_assoc, markovTrace_mul_comm]; exact tr_102 q hq

/-- The trace of `g e_2 e_1 e_3` if `g` acts trivially on `M₀`. -/
theorem tr_bas0 {g : TemperleyLieb R δ 4} (h2 : act2 δ g = 1) :
    markovTrace q hq (g * (e δ 1 * e δ 0 * e δ 2)) = δ := by
  obtain ⟨C, -, h, -⟩ := exists_action δ g
  have := h 1
  rw [h2] at this
  simp only [Fin.sum_univ_two, bas0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
    ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, zero_smul, zero_add,
    one_smul] at this
  rw [this, tr_102]

/-- The trace of `g e_2 e_1` if `g` acts trivially on `M₀`. -/
theorem tr_bas {g : TemperleyLieb R δ 4} (h2 : act2 δ g = 1) :
    markovTrace q hq (g * (e δ 1 * e δ 0)) =
      (δ ^ 2 - 1) * (δ * act3 δ g 0 1 + act3 δ g 1 1 - 1) + δ ^ 2 := by
  obtain ⟨C, h, -, hC⟩ := exists_action δ g
  have h1 := h 1
  have c0 := hC 0 1
  have c1 := hC 1 1
  rw [h2] at c0 c1
  simp only [Fin.sum_univ_two, Fin.sum_univ_three] at c0 c1
  simp [joinCup] at c0 c1
  rw [show bas δ 1 = e δ 1 * e δ 0 from rfl] at h1
  rw [h1]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, map_add, map_smul, smul_eq_mul]
  rw [show bas δ 0 = e δ 0 from rfl, show bas δ 1 = e δ 1 * e δ 0 from rfl,
    show bas δ 2 = e δ 2 * e δ 1 * e δ 0 from rfl, show bas0 δ 0 = e δ 0 * e δ 2 from rfl,
    show bas0 δ 1 = e δ 1 * e δ 0 * e δ 2 from rfl, tr_0, tr_10, tr_210, tr_02, tr_102]
  linear_combination δ * c0 + c1

/-- The part of the word that does not depend on `β`, written in two diagrams. -/
theorem mid (p φ x κ : R) :
    (e δ 1 * (e δ 0 * ((p • 1 + φ • e δ 2) * ((x • 1 + κ • e δ 1) * (e δ 2 * (e δ 1 * e δ 0)))))
      : TemperleyLieb R δ 4) =
    (p * x + φ * x * δ + φ * κ) • (e δ 1 * e δ 0 * e δ 2) + (p * κ) • (e δ 1 * e δ 0) := by
  have w0 : e δ 0 * (e δ 2 * (e δ 1 * e δ 0)) = (e δ 0 * e δ 2 : TemperleyLieb R δ 4) := by
    rw [← mul_assoc, ← r20, mul_assoc, r010, r20]
  have w1 : e δ 1 * (e δ 2 * (e δ 1 * e δ 0)) = (e δ 1 * e δ 0 : TemperleyLieb R δ 4) := by
    rw [← mul_assoc (e δ 2), ← mul_assoc, r121]
  have w2 : e δ 2 * (e δ 2 * (e δ 1 * e δ 0)) =
      δ • (e δ 2 * (e δ 1 * e δ 0) : TemperleyLieb R δ 4) := by
    rw [← mul_assoc, r22, smul_mul_assoc]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, w0, w1, w2, r010, mul_assoc,
    smul_add]
  module

end Traces

section Knot

variable {R : Type*} [CommRing R] (a : Rˣ)

/-- The function `χ` of the paper: the entry of `G (β - 1)` in the row 1 and the column 2, where `β`
is a braid with exponent sum zero and `G` is the Gram matrix of `M`. -/
noncomputable def chi (g : BraidGroup 4) : R :=
  jonesDelta a * act3 (jonesDelta a) (jones 4 a g) 0 1 + act3 (jonesDelta a) (jones 4 a g) 1 1 - 1

/-- `χ` is an entry of the Gram matrix times the matrix of `β - 1`. -/
theorem chi_eq (g : BraidGroup 4) : chi a g =
    ∑ j, gram (jonesDelta a) 0 j * (act3 (jonesDelta a) (jones 4 a g) - 1) j 1 := by
  simp only [Fin.sum_univ_three, chi, Matrix.sub_apply]
  generalize act3 (jonesDelta a) (jones 4 a g) = X
  simp [gram]
  ring

theorem wordTL_append {m : ℕ} (W W' : TangleWord m) :
    wordTL a (W ++ W') = wordTL a W * wordTL a W' := by simp [wordTL]

theorem wordTL_crossWord {m : ℕ} (w : BraidWord m) :
    wordTL a (crossWord w) = (jones m a w.toBraid : TemperleyLieb R (jonesDelta a) m) := by
  induction w with
  | nil => rw [BraidWord.toBraid_nil, map_one, Units.val_one]; rfl
  | cons x w ih =>
    rw [BraidWord.toBraid_cons, map_mul, Units.val_mul, ← ih]
    simp [wordTL, crossWord, pieceTL]

theorem twist_pow (n : ℕ) : ∃ φ : R,
    (((a⁻¹ : Rˣ) : R) • 1 + (a : R) • e (jonesDelta a) 2 : TemperleyLieb R (jonesDelta a) 4) ^ n =
      ((a⁻¹ : Rˣ) : R) ^ n • 1 + φ • e (jonesDelta a) 2 ∧
    jonesDelta a * φ = (-(a : R) ^ 3) ^ n - ((a⁻¹ : Rˣ) : R) ^ n := by
  have hδ := jonesDelta_def a
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    refine ⟨((a⁻¹ : Rˣ) : R) ^ n * a + φ * ((a⁻¹ : Rˣ) : R) + φ * a * jonesDelta a, ?_, ?_⟩
    · rw [pow_succ, h1]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, r22]
      module
    · have e1 : ((a⁻¹ : Rˣ) : R) + a * jonesDelta a = -(a : R) ^ 3 := by
        rw [hδ]; linear_combination (-((a⁻¹ : Rˣ) : R)) * hab
      rw [pow_succ, pow_succ]
      linear_combination (((a⁻¹ : Rˣ) : R) + a * jonesDelta a) * h2 +
        ((-(a : R) ^ 3) ^ n) * e1

/-- **The trace of the word of `K(n, β)`, over every commutative ring.** -/
theorem trace_knotWord (n : ℕ) (w : BraidWord 4)
    (h2 : act2 (jonesDelta a) (jones 4 a w.toBraid) = 1) :
    tr a (wordTL a (knotWord n w)) =
      -((a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4) * (-(a : R) ^ 3) ^ n +
      (1 - ((a⁻¹ : Rˣ) : R) ^ 4) * ((a⁻¹ : Rˣ) : R) ^ n * (jonesDelta a ^ 2 - 1) *
        (chi a w.toBraid + 1) := by
  obtain ⟨φ, h1, hφ⟩ := twist_pow a n
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have hδ := jonesDelta_def a
  have hC : ((a : R) • 1 + ((a⁻¹ : Rˣ) : R) • e (jonesDelta a) 1 :
      TemperleyLieb R (jonesDelta a) 4) * ((a : R) • 1 + ((a⁻¹ : Rˣ) : R) • e (jonesDelta a) 1) =
      ((a : R) ^ 2) • 1 + (1 - ((a⁻¹ : Rˣ) : R) ^ 4) • e (jonesDelta a) 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, r11]
    have : (1 - ((a⁻¹ : Rˣ) : R) ^ 4) = a * ((a⁻¹ : Rˣ) : R) + a * ((a⁻¹ : Rˣ) : R) +
        ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) * jonesDelta a := by
      rw [hδ]; linear_combination (a * ((a⁻¹ : Rˣ) : R) - 1) * hab
    rw [this]; module
  have hrest : wordTL a (restWord n) = e (jonesDelta a) 1 * (e (jonesDelta a) 0 *
      (((((a⁻¹ : Rˣ) : R)) ^ n • 1 + φ • e (jonesDelta a) 2) *
        (((a : R) ^ 2 • 1 + (1 - ((a⁻¹ : Rˣ) : R) ^ 4) • e (jonesDelta a) 1) *
          (e (jonesDelta a) 2 * (e (jonesDelta a) 1 * e (jonesDelta a) 0))))) := by
    rw [← h1, ← hC, wordTL, restWord]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.map_nil, List.prod_cons,
      List.prod_append, List.prod_replicate, List.prod_nil, mul_one, pieceTL, jones_pos, jones_neg,
      mul_assoc]
  rw [knotWord, wordTL_append, wordTL_crossWord, hrest, mid, mul_add, mul_smul_comm, mul_smul_comm,
    map_add, map_smul, map_smul, tr_bas0 _ _ h2, tr_bas _ _ h2, smul_eq_mul, smul_eq_mul, chi]
  have k1 : (a : R) ^ 2 * jonesDelta a + 1 - ((a⁻¹ : Rˣ) : R) ^ 4 =
      -((a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4) := by
    rw [hδ]; linear_combination (-(a * ((a⁻¹ : Rˣ) : R) + 1)) * hab
  linear_combination ((-(a : R) ^ 3) ^ n) * k1 +
    ((a : R) ^ 2 * jonesDelta a + 1 - ((a⁻¹ : Rˣ) : R) ^ 4) * hφ

variable [CharP R 2]

theorem two_zero : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2

/-- **The Kauffman bracket of `K(n, β)` modulo 2.** -/
theorem bracket_knot (hreg : IsLeftRegular (jonesDelta a)) (n : ℕ) (w : BraidWord 4)
    (h2 : act2 (jonesDelta a) (jones 4 a w.toBraid) = 1) :
    bracket a (closureCode (knotWord n w)) = jonesDelta a * (a : R) ^ (3 * n) +
      ((a⁻¹ : Rˣ) : R) ^ (n + 2) * (1 + jonesDelta a ^ 2) * (1 + chi a w.toBraid) := by
  have h0 := two_zero (R := R)
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have hδ : jonesDelta a = (a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2 := by
    rw [jonesDelta_def, CharTwo.neg_eq]
  have hr : IsLeftRegular (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) := by
    rwa [CharTwo.sub_eq_add, add_comm, ← hδ]
  apply hreg
  change jonesDelta a * _ = jonesDelta a * _
  rw [bracket_closureCode a hr, trace_knotWord a n w h2, CharTwo.neg_eq, CharTwo.neg_eq,
    CharTwo.sub_eq_add, CharTwo.sub_eq_add, pow_mul, pow_add]
  generalize chi a w.toBraid = x
  generalize ((a : R) ^ 3) ^ n = N
  have e1 : jonesDelta a ^ 2 = (a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4 := by
    rw [hδ]; linear_combination ((a : R) * ((a⁻¹ : Rˣ) : R)) ^ 2 * h0
  have e2 : jonesDelta a * ((a⁻¹ : Rˣ) : R) ^ 2 = 1 + ((a⁻¹ : Rˣ) : R) ^ 4 := by
    rw [hδ]; linear_combination (a * ((a⁻¹ : Rˣ) : R) + 1) * hab
  linear_combination (-N) * e1 -
    (((a⁻¹ : Rˣ) : R) ^ n * (1 + jonesDelta a ^ 2) * (1 + x)) * e2

end Knot

end PaperB
