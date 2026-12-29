import JonesFitting.Chen

/-!
# Theorem 1.7 for `d ≤ 5`: the bounds are attained

For every `d ≤ 5` and every `j` there is an explicit closed braid whose `c_j` is not divisible by
`3 ^ (ee d j + 1)`. Together with the lower bounds this gives the exact least exponents.
-/

open TauCeti TauCeti.KnotTheory LaurentPolynomial

namespace JonesFitting

/-- There is a closed braid with the given `d` for which `3 ^ (k + 1)` does not divide `c_j`. -/
def Attained (d j k : ℕ) : Prop :=
  ∃ (n : ℕ) (w : BraidWord (n + 1)) (m : ℤ) (c : Polynomial ℤ), d3 (homologyModel w) = d ∧
    IsExpansion w.closure.jonesPolynomial m c ∧ ¬ (3 : ℤ) ^ (k + 1) ∣ c.coeff j

theorem Realises.attained {d j k : ℕ} {c : Polynomial ℤ} (h : Realises d c)
    (hc : ¬ (3 : ℤ) ^ (k + 1) ∣ c.coeff j) : Attained d j k := by
  obtain ⟨w, m, h1, h2⟩ := h
  exact ⟨d, w, m, c, d3_of_b3 w h1, h2, hc⟩

theorem cTrefoil_coeff_zero : cTrefoil.coeff 0 = 3 := by
  simp [cTrefoil, Polynomial.coeff_X, Polynomial.coeff_X_pow]

theorem cTrefoil_coeff_one : cTrefoil.coeff 1 = -5 := by
  simp [cTrefoil, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_succ]

theorem cTrefoil_coeff_two : cTrefoil.coeff 2 = 4 := by
  simp [cTrefoil, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_succ]

/-- The connected sum of `d` trefoils has `c_0 = 3 ^ d`. -/
theorem attained_zero (d : ℕ) : Attained d 0 d := by
  have h := realises_unknot.trefoils d
  rw [zero_add] at h
  refine h.attained ?_
  rw [mul_one, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, cTrefoil_coeff_zero]
  intro h
  have := (pow_dvd_pow_iff (a := (3 : ℤ)) (by norm_num) (by decide)).1 h
  omega

/-- The trivial link with `d + 1` components has `c = ± x ^ d`. After a change of the exponent `m`
the coefficient of `x ^ j` is `± 1`, for every `j ≥ d`. -/
theorem attained_large {d j : ℕ} (h : d ≤ j) : Attained d j 0 := by
  have h1 := (realises_unknot.trivials d).shift (j - d)
  rw [zero_add, mul_one] at h1
  refine h1.attained ?_
  have h2 : ((Polynomial.X - 1 : Polynomial ℤ) ^ (j - d) * (-Polynomial.X) ^ d).coeff j =
      (-1) ^ d := by
    have hm : ((Polynomial.X - 1 : Polynomial ℤ) ^ (j - d)).coeff (j - d) = 1 := by
      have h3 : (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X - Polynomial.C 1 := by simp
      have h4 := (Polynomial.monic_X_sub_C (1 : ℤ)).pow (j - d)
      have h5 : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ (j - d)).natDegree = j - d := by
        rw [(Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [h3]
      have h6 := h4.coeff_natDegree
      rwa [h5] at h6
    have e : (Polynomial.X - 1 : Polynomial ℤ) ^ (j - d) * (-Polynomial.X) ^ d =
        Polynomial.C ((-1) ^ d) * (Polynomial.X - 1) ^ (j - d) * Polynomial.X ^ d := by
      rw [neg_pow]; simp only [map_pow, map_neg, map_one]; ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel] at hm e ⊢
    rw [e, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, hm, mul_one]
  rw [h2]
  rcases neg_one_pow_eq_or ℤ d with h3 | h3 <;> rw [h3] <;> norm_num

theorem coeff_neg_X_mul (c : Polynomial ℤ) (j : ℕ) :
    (-Polynomial.X * c).coeff (j + 1) = -c.coeff j := by
  rw [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_X_mul]

theorem coeff_neg_X_pow_mul (c : Polynomial ℤ) (l j : ℕ) :
    ((-Polynomial.X) ^ l * c).coeff (j + l) = (-1) ^ l * c.coeff j := by
  have e : (-Polynomial.X) ^ l * c = Polynomial.C ((-1) ^ l) * c * Polynomial.X ^ l := by
    rw [neg_pow]; simp only [map_pow, map_neg, map_one]; ring
  rw [e, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul]

/-- `k` trefoils and `l` split trivial components: the coefficient of `x ^ l` is `± 3 ^ k`. -/
theorem attained_trefoils_trivials (k l : ℕ) : Attained (k + l) l k := by
  have h := (realises_unknot.trefoils k).trivials l
  rw [zero_add] at h
  refine h.attained ?_
  have h2 := coeff_neg_X_pow_mul (cTrefoil ^ k * 1) l 0
  rw [zero_add] at h2
  rw [h2, mul_one, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, cTrefoil_coeff_zero]
  intro h3
  have h4 : (3 : ℤ) ^ (k + 1) ∣ 3 ^ k := by
    rcases neg_one_pow_eq_or ℤ l with h5 | h5 <;> rw [h5] at h3 <;> simpa using h3
  have := (pow_dvd_pow_iff (a := (3 : ℤ)) (by norm_num) (by decide)).1 h4
  omega

/-- Two trefoils and `l` split trivial components: the coefficient of `x ^ (l + 1)` is `± 30`. -/
theorem attained_two_trefoils (l : ℕ) : Attained (2 + l) (1 + l) 1 := by
  have h := (realises_unknot.trefoils 2).trivials l
  rw [zero_add] at h
  refine h.attained ?_
  have e : (cTrefoil ^ 2).coeff 1 = -30 := by
    rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, cTrefoil_coeff_zero, cTrefoil_coeff_one]
  rw [coeff_neg_X_pow_mul, mul_one, e]
  rcases neg_one_pow_eq_or ℤ l with h5 | h5 <;> rw [h5] <;> norm_num

/-- The Chen link, with what is used about its coefficients. -/
theorem realises_chen : ∃ c, Realises 4 c ∧ (81 : ℤ) ∣ c.coeff 0 ∧ (27 : ℤ) ∣ c.coeff 1 ∧
    ¬ (9 : ℤ) ∣ c.coeff 2 := by
  have hd := d3_of_b3 chen b3_chen
  obtain ⟨-, ⟨m, c, hV⟩, h⟩ := prime_three_theorem chen
  obtain ⟨h0, h1, h2⟩ := h m c hV
  rw [hd] at h0 h1 h2
  have h0' : (81 : ℤ) ∣ c.coeff 0 := by simpa using h0
  have h1' : (27 : ℤ) ∣ c.coeff 1 := by simpa using h1 1 le_rfl (by norm_num)
  exact ⟨c, ⟨chen, m, b3_chen, hV⟩, h0', h1', chen_coeff_two m c hV h0' h1' (h2 3 (by norm_num))⟩

theorem attained_four_two : Attained 4 2 1 := by
  obtain ⟨c, h, -, -, h2⟩ := realises_chen
  exact h.attained (by simpa using h2)

/-- The Chen link with a split trivial component. -/
theorem attained_five_three : Attained 5 3 1 := by
  obtain ⟨c, h, -, -, h2⟩ := realises_chen
  refine h.trivial.attained ?_
  rw [coeff_neg_X_mul, dvd_neg]; simpa using h2

/-- The connected sum of the Chen link and a trefoil. -/
theorem attained_five_two : Attained 5 2 2 := by
  obtain ⟨c, h, h0, h1, h2⟩ := realises_chen
  refine h.trefoil.attained ?_
  have e : (cTrefoil * c).coeff 2 = 3 * c.coeff 2 - 5 * c.coeff 1 + 4 * c.coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, cTrefoil_coeff_zero, cTrefoil_coeff_one, cTrefoil_coeff_two]
    ring
  rw [e]; norm_num; omega

/-- **All values of Theorem 1.7 for `d ≤ 5` are attained.** -/
theorem attained_of_le_five {d : ℕ} (hd : d ≤ 5) (j : ℕ) : Attained d j (ee d j) := by
  by_cases hj : d ≤ j
  · have h : ee d j = 0 := by unfold ee ff; split_ifs <;> omega
    rw [h]; exact attained_large hj
  · interval_cases d <;> interval_cases j
    all_goals first
      | exact attained_zero _
      | exact attained_trefoils_trivials 1 1
      | exact attained_two_trefoils 0
      | exact attained_trefoils_trivials 2 1
      | exact attained_two_trefoils 1
      | exact attained_trefoils_trivials 3 1
      | exact attained_four_two
      | exact attained_two_trefoils 2
      | exact attained_trefoils_trivials 4 1
      | exact attained_five_two
      | exact attained_five_three
      | exact attained_two_trefoils 3

/-- The function of Theorem 1.7, written as in the paper. -/
theorem ee_eq (d j : ℕ) : ee d j =
    if j = 0 then d
    else if 2 * j ≤ d then d - 2 * j + 1
    else if j < min d ((d + 1) / 2 + 2) then 1 else 0 := by
  unfold ee ff; split_ifs <;> omega

/-- **Theorem 1.7 for closed braids and `d ≤ 5`**: `ee d j` is the largest `k` such that `3 ^ k`
divides `c_j` for all closed braids with this `d` and all their expansions. -/
theorem exact_of_le_five {d : ℕ} (hd : d ≤ 5) (j k : ℕ) :
    (∀ (n : ℕ) (w : BraidWord (n + 1)) (m : ℤ) (c : Polynomial ℤ), d3 (homologyModel w) = d →
      IsExpansion w.closure.jonesPolynomial m c → (3 : ℤ) ^ k ∣ c.coeff j) ↔ k ≤ ee d j := by
  constructor
  · intro h
    obtain ⟨n, w, m, c, h1, h2, h3⟩ := attained_of_le_five hd j
    by_contra hk
    exact h3 ((pow_dvd_pow _ (by omega)).trans (h n w m c h1 h2))
  · rintro hk n w m c rfl hV
    exact (pow_dvd_pow _ hk).trans
      (three_pow_ee_dvd_coeff (homologyModel w) w (homologyModelEquiv w) m c hV j)

end JonesFitting
