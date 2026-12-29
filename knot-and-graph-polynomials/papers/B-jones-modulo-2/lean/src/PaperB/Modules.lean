import PaperB.Trace

/-!
# The modules `M` and `M₀` and the inserted tangle

The Temperley-Lieb algebra on four strands acts on the span `M` of the diagrams `cup_1, cup_2, cup_3`
from 2 to 4 points (modulo diagrams with a cap at the bottom), and on the span `M₀` of the two
diagrams from 0 to 4 points. Both actions are given by explicit matrices, `act3` and `act2`.

Everything here holds over every commutative ring, also with signs. In the paper it is stated modulo 2.
-/

open TauCeti TauCeti.TemperleyLieb TauCeti.BraidGroup Matrix

namespace PaperB

section Actions

variable {R : Type*} [CommRing R] (δ : R)

/-- The Gram matrix of `cup_1, cup_2, cup_3`. -/
def gram : Matrix (Fin 3) (Fin 3) R := !![δ, 1, 0; 1, δ, 1; 0, 1, δ]

/-- The matrix of `e_i` on `M`: `e_i cup_j = G_ij cup_i`. -/
def mat3 (i : Fin (4 - 1)) : Matrix (Fin 3) (Fin 3) R :=
  ![!![δ, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, δ, 1; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, δ]] i

theorem mat3_apply (i : Fin (4 - 1)) (j k : Fin 3) :
    mat3 δ i j k = if j = i then gram δ i k else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [mat3, gram]

/-- The matrix of `e_i` on `M₀`, with the basis `m_1` (pairs 12, 34) and `m_2` (pairs 14, 23). -/
def mat2 (i : Fin (4 - 1)) : Matrix (Fin 2) (Fin 2) R :=
  ![!![δ, 1; 0, 0], !![0, 0; 1, δ], !![δ, 1; 0, 0]] i

/-- The action on `M`. -/
noncomputable def act3 : TemperleyLieb R δ 4 →ₐ[R] Matrix (Fin 3) (Fin 3) R :=
  lift (mat3 δ)
    (by intro i; fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
          simp [mat3, Matrix.mul_apply, Fin.sum_univ_three])
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;>
          (ext j k; fin_cases j <;> fin_cases k <;>
            simp [mat3, Matrix.mul_apply, Fin.sum_univ_three]))
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;>
          (ext j k; fin_cases j <;> fin_cases k <;>
            simp [mat3, Matrix.mul_apply, Fin.sum_univ_three]))

/-- The action on `M₀`. -/
noncomputable def act2 : TemperleyLieb R δ 4 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  lift (mat2 δ)
    (by intro i; fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
          simp [mat2, Matrix.mul_apply, Fin.sum_univ_two])
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;>
          (ext j k; fin_cases j <;> fin_cases k <;>
            simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]))
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;>
          (ext j k; fin_cases j <;> fin_cases k <;>
            simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]))

theorem act3_e (i : Fin (4 - 1)) : act3 δ (e δ i) = mat3 δ i := lift_e _ _ _ _ i

theorem act2_e (i : Fin (4 - 1)) : act2 δ (e δ i) = mat2 δ i := lift_e _ _ _ _ i

/-- `cup_1, cup_2, cup_3` with a cap on the first two bottom points added. -/
noncomputable def bas : Fin 3 → TemperleyLieb R δ 4 :=
  ![e δ 0, e δ 1 * e δ 0, e δ 2 * e δ 1 * e δ 0]

/-- `m_1, m_2` with two caps at the bottom added. -/
noncomputable def bas0 : Fin 2 → TemperleyLieb R δ 4 := ![e δ 0 * e δ 2, e δ 1 * e δ 0 * e δ 2]

theorem r00 : e δ 0 * e δ 0 = δ • (e δ 0 : TemperleyLieb R δ 4) := e_mul_self _
theorem r11 : e δ 1 * e δ 1 = δ • (e δ 1 : TemperleyLieb R δ 4) := e_mul_self _
theorem r22 : e δ 2 * e δ 2 = δ • (e δ 2 : TemperleyLieb R δ 4) := e_mul_self _
theorem r010 : e δ 0 * (e δ 1 * e δ 0) = (e δ 0 : TemperleyLieb R δ 4) := by
  rw [← mul_assoc]; exact e_mul_e_mul_e (.inl rfl)
theorem r101 : e δ 1 * (e δ 0 * e δ 1) = (e δ 1 : TemperleyLieb R δ 4) := by
  rw [← mul_assoc]; exact e_mul_e_mul_e (.inr rfl)
theorem r121 : e δ 1 * (e δ 2 * e δ 1) = (e δ 1 : TemperleyLieb R δ 4) := by
  rw [← mul_assoc]; exact e_mul_e_mul_e (.inl rfl)
theorem r212 : e δ 2 * (e δ 1 * e δ 2) = (e δ 2 : TemperleyLieb R δ 4) := by
  rw [← mul_assoc]; exact e_mul_e_mul_e (.inr rfl)
theorem r20 : e δ 2 * e δ 0 = (e δ 0 * e δ 2 : TemperleyLieb R δ 4) :=
  (commute_e (δ := δ) (i := 2) (j := 0) (.inr le_rfl)).eq

/-- The map from `M` to `M₀` that joins the two bottom points by a cup. -/
def joinCup : Matrix (Fin 2) (Fin 3) R := !![1, 0, 1; 0, 1, 0]

/-- The five diagrams from 2 to 4 points span a left ideal, on which the algebra acts by `act3` and
`act2` and a matrix `C` that connects them. Closing the bottom by a cup determines `δ C`. -/
theorem exists_action (x : TemperleyLieb R δ 4) : ∃ C : Matrix (Fin 2) (Fin 3) R,
    (∀ k, x * bas δ k = ∑ j, act3 δ x j k • bas δ j + ∑ j, C j k • bas0 δ j) ∧
    (∀ k, x * bas0 δ k = ∑ j, act2 δ x j k • bas0 δ j) ∧
    ∀ i k, δ * C i k = ∑ j, act2 δ x i j * joinCup j k - ∑ j, joinCup i j * act3 δ x j k := by
  induction x using TemperleyLieb.induction with
  | e i =>
    refine ⟨![!![0, 0, 1; 0, 0, 0], 0, !![1, 0, 0; 0, 0, 0]] i, ?_, ?_, ?_⟩
    · have h0 : e δ 0 * (e δ 2 * (e δ 1 * e δ 0)) = (e δ 0 * e δ 2 : TemperleyLieb R δ 4) := by
        rw [← mul_assoc, ← r20, mul_assoc, r010, r20]
      have h1 : e δ 1 * (e δ 2 * (e δ 1 * e δ 0)) = (e δ 1 * e δ 0 : TemperleyLieb R δ 4) := by
        rw [← mul_assoc (e δ 2), ← mul_assoc, r121]
      have h2 : e δ 2 * (e δ 2 * (e δ 1 * e δ 0)) =
          δ • (e δ 2 * (e δ 1 * e δ 0) : TemperleyLieb R δ 4) := by
        rw [← mul_assoc, r22, smul_mul_assoc]
      have h3 : e δ 1 * (e δ 1 * e δ 0) = δ • (e δ 1 * e δ 0 : TemperleyLieb R δ 4) := by
        rw [← mul_assoc, r11, smul_mul_assoc]
      intro k
      rw [act3_e]
      fin_cases i <;> fin_cases k <;>
        simp [bas, bas0, mat3, Fin.sum_univ_three, Fin.sum_univ_two, mul_assoc, r00, r010, r20,
          h0, h1, h2, h3]
    · have h0 : e δ 0 * (e δ 0 * e δ 2) = δ • (e δ 0 * e δ 2 : TemperleyLieb R δ 4) := by
        rw [← mul_assoc, r00, smul_mul_assoc]
      have h1 : e δ 0 * (e δ 1 * (e δ 0 * e δ 2)) = (e δ 0 * e δ 2 : TemperleyLieb R δ 4) := by
        rw [← mul_assoc (e δ 1), ← mul_assoc, r010]
      have h2 : e δ 1 * (e δ 1 * (e δ 0 * e δ 2)) =
          δ • (e δ 1 * (e δ 0 * e δ 2) : TemperleyLieb R δ 4) := by
        rw [← mul_assoc, r11, smul_mul_assoc]
      have h3 : e δ 2 * (e δ 0 * e δ 2) = δ • (e δ 0 * e δ 2 : TemperleyLieb R δ 4) := by
        rw [← mul_assoc, r20, mul_assoc, r22, mul_smul_comm]
      have h4 : e δ 2 * (e δ 1 * (e δ 0 * e δ 2)) = (e δ 0 * e δ 2 : TemperleyLieb R δ 4) := by
        rw [← r20, ← mul_assoc (e δ 1), ← mul_assoc, r212]
      intro k
      rw [act2_e]
      fin_cases i <;> fin_cases k <;>
        simp [bas0, mat2, Fin.sum_univ_two, mul_assoc, h0, h1, h2, h3, h4]
    · rw [act2_e, act3_e]
      intro j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [mat2, mat3, joinCup, Fin.sum_univ_three, Fin.sum_univ_two]
  | algebraMap r =>
    refine ⟨0, ?_, ?_, ?_⟩
    · intro k; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, ite_smul]
    · intro k; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, ite_smul]
    · intro j k
      fin_cases j <;> fin_cases k <;>
        simp [Algebra.algebraMap_eq_smul_one, joinCup, Fin.sum_univ_three, Fin.sum_univ_two]
  | add x y hx hy =>
    obtain ⟨C, h1, h2, h3⟩ := hx
    obtain ⟨C', h1', h2', h3'⟩ := hy
    refine ⟨C + C', ?_, ?_, ?_⟩
    · intro k
      rw [add_mul, h1, h1']
      simp only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]; abel
    · intro k
      rw [add_mul, h2, h2']
      simp only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    · intro i k
      have e := h3 i k
      have e' := h3' i k
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, map_add, Matrix.add_apply] at e e' ⊢
      linear_combination e + e'
  | mul x y hx hy =>
    obtain ⟨C, h1, h2, h3⟩ := hx
    obtain ⟨C', h1', h2', h3'⟩ := hy
    refine ⟨C * act3 δ y + act2 δ x * C', ?_, ?_, ?_⟩
    · intro k
      rw [mul_assoc, h1', mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_smul_comm, h1, h2, map_mul, Matrix.mul_apply, Matrix.add_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, smul_add, smul_smul, add_smul]
      module
    · intro k
      rw [mul_assoc, h2', Finset.mul_sum]
      simp only [mul_smul_comm, h2, map_mul, Matrix.mul_apply, Fin.sum_univ_two, smul_add, smul_smul,
        add_smul]
      module
    · intro i k
      have e := fun l => h3 i l
      have e' := fun l => h3' l k
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, map_mul, Matrix.add_apply,
        Matrix.mul_apply] at e e' ⊢
      linear_combination act3 δ y 0 k * e 0 + act3 δ y 1 k * e 1 + act3 δ y 2 k * e 2 +
        act2 δ x i 0 * e' 0 + act2 δ x i 1 * e' 1

end Actions

end PaperB
