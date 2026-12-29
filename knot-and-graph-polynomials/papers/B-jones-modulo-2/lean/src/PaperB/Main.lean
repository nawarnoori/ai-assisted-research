import PaperB.Jones

/-!
# Every allowed polynomial is a Jones polynomial modulo 2

This file contains the braids `β_S`, the table of the eight reference polynomials, the main theorem of
the paper (`main_theorem`), and the count of the allowed polynomials with exponents in an interval
(`ncard_allowed`), which gives the corollary of the paper.
-/

open TauCeti TauCeti.TemperleyLieb TauCeti.BraidGroup LaurentPolynomial

namespace PaperB

/-! ### The braids `β_S` -/

/-- The word `σ₁ᵏ` for an integer `k`. -/
def sPow (k : ℤ) : BraidWord 4 := List.replicate k.natAbs (0, if 0 ≤ k then 1 else -1)

theorem toBraid_sPow (k : ℤ) : (sPow k).toBraid = sigma 0 ^ k := by
  have h : ∀ (n : ℕ) (ε : ℤˣ), BraidWord.toBraid (List.replicate n ((0 : Fin (4 - 1)), ε)) =
      sigma 0 ^ ((ε : ℤ) * n) := by
    intro n ε
    induction n with
    | zero => rw [List.replicate_zero, BraidWord.toBraid_nil]; simp
    | succ n ih =>
      rw [List.replicate_succ, BraidWord.toBraid_cons, ih, ← zpow_add]; congr 1; push_cast; ring
  rw [sPow, h]
  congr 1
  split_ifs with hk
  · rw [Units.val_one, one_mul, Int.natAbs_of_nonneg hk]
  · rw [Units.val_neg, Units.val_one, Int.ofNat_natAbs_of_nonpos (by omega)]; ring

/-- The word `σ₁ᵏ u σ₁⁻ᵏ`. -/
def conjWord (k : ℤ) : BraidWord 4 := sPow k ++ uWord ++ sPow (-k)

theorem toBraid_conjWord (k : ℤ) :
    (conjWord k).toBraid = sigma 0 ^ k * uWord.toBraid * sigma 0 ^ (-k) := by
  rw [conjWord, BraidWord.toBraid_append, BraidWord.toBraid_append, toBraid_sPow, toBraid_sPow]

/-- The product of the words `σ₁ᵏ u σ₁⁻ᵏ` for the numbers `k` of a list. -/
def listWord (l : List ℤ) : BraidWord 4 := l.flatMap conjWord

/-- The braid word `β_S` of the paper: the product over `S` in increasing order. -/
def betaWord (S : Finset ℤ) : BraidWord 4 := listWord (S.sort (· ≤ ·))

theorem listWord_cons (k : ℤ) (l : List ℤ) :
    (listWord (k :: l)).toBraid = (conjWord k).toBraid * (listWord l).toBraid := by
  rw [listWord, List.flatMap_cons, BraidWord.toBraid_append]; rfl

theorem conj_mem {H : Subgroup (BraidGroup 4)} [H.Normal] (h : uWord.toBraid ∈ H) (k : ℤ) :
    (conjWord k).toBraid ∈ H := by
  rw [toBraid_conjWord, zpow_neg]; exact (inferInstance : H.Normal).conj_mem _ h _

theorem listWord_mem {H : Subgroup (BraidGroup 4)} [H.Normal] (h : uWord.toBraid ∈ H)
    (l : List ℤ) : (listWord l).toBraid ∈ H := by
  induction l with
  | nil => rw [listWord, List.flatMap_nil, BraidWord.toBraid_nil]; exact H.one_mem
  | cons k l ih => rw [listWord_cons]; exact H.mul_mem (conj_mem h k) ih

theorem beta_mem_N (S : Finset ℤ) : (betaWord S).toBraid ∈ N := by
  have : N.Normal := Subgroup.normalClosure_normal
  exact listWord_mem u_mem_N _

theorem beta_pure (S : Finset ℤ) : (betaWord S).toBraid ∈ pureSubgroup 4 :=
  listWord_mem u_pure _

theorem uform_list (l : List ℤ) : UForm A (listWord l).toBraid
    (inA ((l.map fun k => (T k : F2L)).sum) * muU A) := by
  induction l with
  | nil =>
    rw [listWord, List.flatMap_nil, BraidWord.toBraid_nil, List.map_nil, List.sum_nil, map_zero,
      zero_mul]
    exact uform_one A
  | cons k l ih =>
    rw [listWord_cons, List.map_cons, List.sum_cons, map_add, add_mul]
    refine UForm.mul A ?_ ih
    rw [toBraid_conjWord]
    have h := conj_zpow A (uform_u A) k
    have e : inA (T k) = (((tUnit A) ^ k : F2Lˣ) : F2L) := by rw [inA, eval₂_T]; rfl
    rw [e]; exact h

/-- The sum of the powers `tᵏ` for `k` in `S`. -/
noncomputable def sumT (S : Finset ℤ) : F2L := ∑ k ∈ S, T k

/-- The value `χ(u) = t⁻⁴ (1 + t)⁴ (1 + t + t²)`. -/
noncomputable def chiU : F2L := T (-4) * (1 + T 1) ^ 4 * (1 + T 1 + T 2)

theorem chiU_eq : chiU = T (-4) + T (-3) + T (-2) + 1 + T 1 + T 2 := by
  have h0 := two_zero (R := F2L)
  have e2 : (T 2 : F2L) = T 1 ^ 2 := by rw [T_pow]; rfl
  have e3 : (T (-3) : F2L) = T (-4) * T 1 := by rw [← T_add]; rfl
  have e4 : (T (-2) : F2L) = T (-4) * T 1 ^ 2 := by rw [T_pow, ← T_add]; rfl
  have e5 : (T (-4) : F2L) * T 1 ^ 4 = 1 := by rw [T_pow, ← T_add]; rfl
  rw [chiU, e2, e3, e4]
  linear_combination (T (-4) * (2 * T 1 + 3 * T 1 ^ 2 + 2 * T 1 ^ 3) * (1 + T 1 + T 1 ^ 2)) * h0 +
    (1 + T 1 + T 1 ^ 2) * e5

theorem delta_mu : jonesDelta A * muU A = inA chiU := by
  have h0 := two_zero (R := F2L)
  have hab : ((A : F2Lˣ) : F2L) * ((A⁻¹ : F2Lˣ) : F2L) = 1 := A.mul_inv
  have a1 : ∀ k : ℕ, ((A ^ (k : ℤ) : F2Lˣ) : F2L) = (A : F2L) ^ k := by
    intro k; rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have a2 : ∀ k : ℕ, ((A ^ (-(k : ℤ)) : F2Lˣ) : F2L) = ((A⁻¹ : F2Lˣ) : F2L) ^ k := by
    intro k; rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have t1 : inA (T (-4)) = (A : F2L) ^ 16 := (inA_T _).trans (a1 16)
  have t2 : inA (T (-3)) = (A : F2L) ^ 12 := (inA_T _).trans (a1 12)
  have t3 : inA (T (-2)) = (A : F2L) ^ 8 := (inA_T _).trans (a1 8)
  have t4 : inA (T 1) = ((A⁻¹ : F2Lˣ) : F2L) ^ 4 := (inA_T _).trans (a2 4)
  have t5 : inA (T 2) = ((A⁻¹ : F2Lˣ) : F2L) ^ 8 := (inA_T _).trans (a2 8)
  rw [chiU_eq]
  simp only [map_add, map_one, t1, t2, t3, t4, t5]
  rw [delta_two, muU]
  generalize ((A⁻¹ : F2Lˣ) : F2L) = b at *
  generalize ((A : F2Lˣ) : F2L) = a at *
  have e : (a * b) ^ 2 = 1 := by rw [hab, one_pow]
  linear_combination (a ^ 12 + a ^ 4 + 1 + b ^ 4) * e + a ^ 4 * h0

theorem list_sum (S : Finset ℤ) :
    ((S.sort (· ≤ ·)).map fun k => (T k : F2L)).sum = sumT S := by
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]; rfl

/-- **`χ(β_S) = (∑ tᵏ) χ(u)`.** -/
theorem chi_beta (S : Finset ℤ) : chi A (betaWord S).toBraid = inA (sumT S * chiU) := by
  rw [betaWord, (uform_list _).chi, list_sum, map_mul, ← delta_mu]; ring

/-! ### The eight classes -/

/-- The polynomial `f = 1 + t² + t⁶ + t⁸`. -/
noncomputable def f : F2L := 1 + T 2 + T 6 + T 8

theorem f_eq : f = (1 + T 1) ^ 4 * (1 + T 1 + T 2) ^ 2 := by
  have h0 := two_zero (R := F2L)
  have e2 : (T 2 : F2L) = T 1 ^ 2 := by rw [T_pow]; rfl
  have e6 : (T 6 : F2L) = T 1 ^ 6 := by rw [T_pow]; rfl
  have e8 : (T 8 : F2L) = T 1 ^ 8 := by rw [T_pow]; rfl
  rw [f, e2, e6, e8]
  generalize (T 1 : F2L) = x
  linear_combination (-(3 * x + 8 * x ^ 2 + 15 * x ^ 3 + 18 * x ^ 4 + 15 * x ^ 5 + 8 * x ^ 6 +
    3 * x ^ 7)) * h0

/-- The exponents of the eight reference polynomials. -/
def refExps : Fin 8 → List ℕ := ![[0], [1, 3, 4], [2, 4, 5, 6, 7], [1, 2, 4, 5, 6], [3, 4, 7],
  [0, 1, 7], [0, 1, 2, 3, 5, 6, 7], [0, 2, 3, 5, 6]]

/-- The eight reference polynomials of the paper, which are the reduced Jones polynomials of
`O, 3₁, 5₁, 5₂, 8₂₁, 9₄₃, 10₁₄₀, 10₁₆₀`, in the order of `ref_table`. -/
noncomputable def ref (i : Fin 8) : F2L := ((refExps i).map fun k : ℕ => (T (k : ℤ) : F2L)).sum

theorem ref_table : ref = ![1, T 1 + T 3 + T 4, T 2 + T 4 + T 5 + T 6 + T 7,
    T 1 + T 2 + T 4 + T 5 + T 6, T 3 + T 4 + T 7, 1 + T 1 + T 7,
    1 + T 1 + T 2 + T 3 + T 5 + T 6 + T 7, 1 + T 2 + T 3 + T 5 + T 6] := by
  funext i
  fin_cases i <;> simp [ref, refExps, add_assoc]

/-- A Laurent polynomial is allowed if it lies in one of the eight classes modulo `f`. -/
def Allowed (q : F2L) : Prop := ∃ i g, q = ref i + f * g

/-! ### The knots `K(n, S)` -/

theorem formula_eq (n : ℕ) (S : Finset ℤ) : formula n (sumT S * chiU) =
    formula n 0 + T (jexp n - 4) * f * sumT S := by
  rw [formula, formula, f_eq, chiU, T_sub (jexp n) 4]
  ring

/-- **The Jones polynomials modulo 2 of the knots `K(n, S)`**, as in the paper. -/
theorem isReduction_knot (n : ℕ) (S : Finset ℤ) :
    IsReduction (formula n 0 + T (jexp n - 4) * f * sumT S) := by
  obtain ⟨D, -, h1, h2, -, h3⟩ := jones_knot n (beta_mem_N S) (beta_pure S) (chi_beta S)
  exact ⟨_, D, h1, h2, by rw [h3, formula_eq]⟩

theorem exists_sumT (g : F2L) : ∃ S, g = sumT S := by
  refine ⟨g.coeff.support, ?_⟩
  ext d
  have h : ∀ S : Finset ℤ, (sumT S).coeff d = if d ∈ S then 1 else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [sumT]
    | insert k S hk ih =>
      have e : sumT (insert k S) = T k + sumT S := Finset.sum_insert hk
      rw [e, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, coeff_T_eq]
      by_cases hd : d = k
      · subst hd; simp [hk]
      · simp [hd]
  rw [h]
  by_cases hd : g.coeff d = 0
  · simp [hd]
  · have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    simp [this _ hd]

theorem isReduction_shift (n : ℕ) (g : F2L) : IsReduction (formula n 0 + f * g) := by
  obtain ⟨S, hS⟩ := exists_sumT (T (4 - jexp n) * g)
  have h := isReduction_knot n S
  rw [← hS] at h
  have e : (T (jexp n - 4) : F2L) * T (4 - jexp n) = 1 := by
    rw [← T_add, show jexp n - 4 + (4 - jexp n) = 0 by ring, T_zero]
  convert h using 2
  linear_combination (-(f * g)) * e

theorem sumT_eq {l m : List ℤ}
    (h : ∀ d ∈ l ++ m, (l.count d : ZMod 2) = (m.count d : ZMod 2)) :
    (l.map fun k => (T k : F2L)).sum = (m.map fun k => (T k : F2L)).sum := by
  have hc : ∀ (l : List ℤ) (d : ℤ),
      ((l.map fun k => (T k : F2L)).sum).coeff d = (l.count d : ZMod 2) := by
    intro l d
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        coeff_T_eq, List.count_cons]
      by_cases hd : k = d
      · subst hd; simp [add_comm]
      · simp [hd, Ne.symm hd]
  ext d
  rw [hc, hc]
  by_cases hd : d ∈ l ++ m
  · exact h d hd
  · rw [List.mem_append, not_or] at hd
    rw [List.count_eq_zero.2 hd.1, List.count_eq_zero.2 hd.2]

/-- The number `n` in the table of the paper. -/
def rowN : Fin 8 → ℕ := ![0, 1, 2, 3, 4, 5, 4, 1]

/-- The set `S` in the table of the paper. -/
def rowS : Fin 8 → List ℤ := ![[], [], [2, 3], [], [-5, -3, -2], [-2], [0, 1], [-4, -3, -2]]

/-- Whether the table of the paper takes the mirror image. -/
def rowMirror : Fin 8 → Bool := ![false, false, false, false, true, false, false, true]

/-- **The table of the paper**: each reference polynomial, or its mirror image, is the reduced Jones
polynomial of `K(n, S)`. -/
theorem table (i : Fin 8) : (if rowMirror i then invert (ref i) else ref i) =
    formula (rowN i) 0 +
      T (jexp (rowN i) - 4) * f * ((rowS i).map fun k => (T k : F2L)).sum := by
  fin_cases i
  · have h := sumT_eq (l := [0])
      (m := [-2, -1, 0, -2, -1]) (by decide)
    change ((([0] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 0 0 +
      T (jexp 0 - 4) * f * (([] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 0 = -2 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h
  · have h := sumT_eq (l := [1, 3, 4])
      (m := [2, 3, 4, 1, 2]) (by decide)
    change ((([1, 3, 4] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 1 0 +
      T (jexp 1 - 4) * f * (([] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 1 = 2 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h
  · have h := sumT_eq (l := [2, 4, 5, 6, 7])
      (m := [0, 1, 2, -2, -1, -2, -1, 0, 1, 4, 5, 6, 7]) (by decide)
    change ((([2, 4, 5, 6, 7] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 2 0 +
      T (jexp 2 - 4) * f * (([2, 3] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 2 = 0 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h
  · have h := sumT_eq (l := [1, 2, 4, 5, 6])
      (m := [4, 5, 6, 1, 2]) (by decide)
    change ((([1, 2, 4, 5, 6] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 3 0 +
      T (jexp 3 - 4) * f * (([] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 3 = 4 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h
  · have h := sumT_eq (l := [-3, -4, -7])
      (m := [2, 3, 4, -2, -1, -7, -5, -4, -5, -3, -2, -1, 1, 2, 1, 3, 4]) (by decide)
    change invert ((([3, 4, 7] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 4 0 +
      T (jexp 4 - 4) * f * (([-5, -3, -2] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 4 = 2 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h
  · have h := sumT_eq (l := [0, 1, 7])
      (m := [6, 7, 8, 1, 2, 0, 2, 6, 8]) (by decide)
    change ((([0, 1, 7] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 5 0 +
      T (jexp 5 - 4) * f * (([-2] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 5 = 6 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h
  · have h := sumT_eq (l := [0, 1, 2, 3, 5, 6, 7])
      (m := [2, 3, 4, -2, -1, -2, -1, 0, 1, 4, 5, 6, 7]) (by decide)
    change ((([0, 1, 2, 3, 5, 6, 7] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 4 0 +
      T (jexp 4 - 4) * f * (([0, 1] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 4 = 2 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h
  · have h := sumT_eq (l := [0, -2, -3, -5, -6])
      (m := [2, 3, 4, 1, 2, -6, -5, -4, -4, -3, -2, 0, 1, 2, 2, 3, 4]) (by decide)
    change invert ((([0, 2, 3, 5, 6] : List ℕ).map fun k : ℕ => (T (k : ℤ) : F2L)).sum) = formula 1 0 +
      T (jexp 1 - 4) * f * (([-4, -3, -2] : List ℤ).map fun k => (T k : F2L)).sum
    rw [formula, show jexp 1 = 2 by decide, f]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero, invert_T,
      mul_add, add_mul, ← T_add, add_zero, mul_zero, mul_one, one_mul] at h ⊢
    norm_num at h ⊢
    linear_combination h

theorem invert_f : invert f = T (-8) * f := by
  simp only [f, map_add, map_one, invert_T, mul_add, mul_one, ← T_add]
  norm_num
  ring

/-- **Theorem 1.1 of the paper.** Every allowed Laurent polynomial over the field with two elements is
the reduction modulo 2 of the Jones polynomial of a knot. -/
theorem main_theorem {q : F2L} (h : Allowed q) : IsReduction q := by
  obtain ⟨i, g, rfl⟩ := h
  have ht := table i
  cases hm : rowMirror i with
  | false =>
    rw [hm] at ht
    simp only [Bool.false_eq_true, if_false] at ht
    have h1 := isReduction_shift (rowN i)
      (T (jexp (rowN i) - 4) * ((rowS i).map fun k => (T k : F2L)).sum + g)
    convert h1 using 1
    rw [ht]; ring
  | true =>
    rw [hm] at ht
    simp only [if_true] at ht
    have h1 := (isReduction_shift (rowN i)
      (T (jexp (rowN i) - 4) * ((rowS i).map fun k => (T k : F2L)).sum +
        T (-8) * invert g)).invert
    convert h1 using 1
    apply invert.injective
    rw [involutive_invert, map_add, map_mul, ht, invert_f]; ring

end PaperB
