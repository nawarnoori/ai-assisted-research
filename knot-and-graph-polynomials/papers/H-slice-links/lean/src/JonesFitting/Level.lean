import Mathlib

/-!
# Divisibility by `3` from the size of a value

`ξ = 1 + t` with `t` a primitive sixth root of unity satisfies `ξ² = 3 ξ - 3`, and `|ξ|² = 3`. If a
polynomial `c` with integer coefficients has `|c(ξ)|² = 3 ^ d` and its low coefficients are divisible
by high powers of `3`, then the next coefficients are divisible by `3`.
-/

open Polynomial

namespace JonesFitting

/-- A complex number `ξ` with `ξ² = 3 ξ - 3` and complex conjugate `3 - ξ`. -/
structure IsXi (ξ : ℂ) : Prop where
  sq : ξ ^ 2 = 3 * ξ - 3
  conj : (starRingEnd ℂ) ξ = 3 - ξ

variable {ξ : ℂ} (hξ : IsXi ξ)

include hξ

theorem normSq_int (α β : ℤ) :
    ‖(α : ℂ) + β * ξ‖ ^ 2 = ((α ^ 2 + 3 * (α * β + β ^ 2) : ℤ) : ℝ) := by
  have h : ((‖(α : ℂ) + β * ξ‖ ^ 2 : ℝ) : ℂ) = (((α ^ 2 + 3 * (α * β + β ^ 2) : ℤ) : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_mul, hξ.conj]
    simp only [map_intCast]
    push_cast
    linear_combination (-(β : ℂ) ^ 2) * hξ.sq
  exact_mod_cast h

theorem norm_xi : ‖ξ‖ ^ 2 = 3 := by
  have := normSq_int hξ 0 1
  simpa using this

theorem aeval_eq (p : ℤ[X]) : ∃ α β : ℤ, aeval ξ p = α + β * ξ ∧ (3 : ℤ) ∣ α - p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨α, β, h1, h2⟩ := hp
    obtain ⟨α', β', h1', h2'⟩ := hq
    refine ⟨α + α', β + β', ?_, ?_⟩
    · rw [map_add, h1, h1']; push_cast; ring
    · rw [coeff_add]; have := dvd_add h2 h2'; convert this using 1; ring
  | monomial n z =>
    have h : ∀ n : ℕ, ∃ α β : ℤ, ξ ^ n = α + β * ξ ∧ (3 : ℤ) ∣ α - if n = 0 then 1 else 0 := by
      intro n
      induction n with
      | zero => exact ⟨1, 0, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨α, β, h1, -⟩ := ih
        refine ⟨-3 * β, α + 3 * β, ?_, by simp⟩
        rw [pow_succ, h1]; push_cast
        linear_combination (β : ℂ) * hξ.sq
    obtain ⟨α, β, h1, h2⟩ := h n
    refine ⟨z * α, z * β, ?_, ?_⟩
    · rw [aeval_monomial, h1]; push_cast; simp; ring
    · rw [coeff_monomial, Finsupp.single_apply]
      have := h2.mul_left z
      convert this using 1
      by_cases hn : n = 0
      · rw [ite_eq_left hn, ite_eq_left hn]; ring
      · rw [ite_eq_right hn, ite_eq_right hn]; ring

theorem three_dvd_of_norm {p : ℤ[X]} {m d : ℕ} (hm : m < d)
    (h : ‖ξ ^ m * aeval ξ p‖ ^ 2 = 3 ^ d) : (3 : ℤ) ∣ p.coeff 0 := by
  obtain ⟨α, β, h1, h2⟩ := aeval_eq hξ p
  rw [h1, norm_mul, mul_pow, normSq_int hξ, norm_pow, ← pow_mul, mul_comm m, pow_mul, norm_xi hξ]
    at h
  have h3 : (3 : ℤ) ^ m * (α ^ 2 + 3 * (α * β + β ^ 2)) = 3 ^ d := by exact_mod_cast h
  obtain ⟨k, rfl⟩ : ∃ k, d = m + (k + 1) := ⟨d - m - 1, by omega⟩
  rw [pow_add, pow_succ] at h3
  have h4 := mul_left_cancel₀ (by positivity) h3
  have h5 : (3 : ℤ) ∣ α ^ 2 := ⟨3 ^ k - (α * β + β ^ 2), by linear_combination h4⟩
  have h6 : (3 : ℤ) ∣ α := Int.prime_three.dvd_of_dvd_pow h5
  have := dvd_sub h6 h2
  simpa using this

omit hξ in
/-- `z` is `ξ ^ m` times an integer polynomial in `ξ`. -/
def Lev (ξ : ℂ) (m : ℕ) (z : ℂ) : Prop := ∃ p : ℤ[X], z = ξ ^ m * aeval ξ p

omit hξ in
theorem Lev.mono {m m' : ℕ} (h : m' ≤ m) {z : ℂ} (hz : Lev ξ m z) : Lev ξ m' z := by
  obtain ⟨p, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨X ^ k * p, by rw [map_mul, map_pow, aeval_X, pow_add]; ring⟩

omit hξ in
theorem Lev.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) {m : ℕ} (h : ∀ i ∈ s, Lev ξ m (f i)) :
    Lev ξ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨p, hp⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨q, hq⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨p + q, by rw [Finset.sum_insert hi, hp, hq, map_add]; ring⟩

theorem lev_term {k j : ℕ} {z : ℤ} (h : (3 : ℤ) ^ k ∣ z) : Lev ξ (2 * k + j) (z * ξ ^ j) := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨C y * (2 - X) ^ k, ?_⟩
  have h3 : (3 : ℂ) = ξ ^ 2 * (2 - ξ) := by linear_combination (ξ + 1) * hξ.sq
  have h2 : aeval ξ (2 : ℤ[X]) = 2 := map_ofNat _ 2
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, h2]
  push_cast
  conv_lhs => rw [h3]
  simp only [algebraMap_int_eq, eq_intCast]
  rw [mul_pow, ← pow_mul, pow_add]; ring

theorem three_dvd_coeff_of_lev {c : ℤ[X]} {m d : ℕ} (hm : m < d) (hc : ‖aeval ξ c‖ ^ 2 = 3 ^ d)
    (h : ∀ j, j ≠ m → Lev ξ (m + 1) (c.coeff j * ξ ^ j)) : (3 : ℤ) ∣ c.coeff m := by
  have h1 : aeval ξ c = ∑ j ∈ Finset.range (c.natDegree + 1 + m), (c.coeff j : ℂ) * ξ ^ j := by
    rw [aeval_eq_sum_range' (n := c.natDegree + 1 + m) (by omega)]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : m < c.natDegree + 1 + m))] at h1
  obtain ⟨p, hp⟩ := Lev.sum (ξ := ξ) ((Finset.range (c.natDegree + 1 + m)).erase m)
    (fun j => (c.coeff j : ℂ) * ξ ^ j) (m := m + 1) fun j hj => h j (Finset.ne_of_mem_erase hj)
  rw [hp] at h1
  have h2 : aeval ξ c = ξ ^ m * aeval ξ (C (c.coeff m) + X * p) := by
    rw [h1, map_add, map_mul, aeval_C, aeval_X, pow_succ]
    simp only [algebraMap_int_eq, eq_intCast]; ring
  rw [h2] at hc
  have := three_dvd_of_norm hξ hm hc
  simpa using this

/-- If `|c(ξ)|² = 3 ^ d` and `9 ^ (d - 2 j)` divides `c_j` for `2 j < d`, then `3` divides `c_j` for
all `j < min (d, ⌈d / 2⌉ + 2)`. -/
theorem three_dvd_coeff {c : ℤ[X]} {d : ℕ} (hc : ‖aeval ξ c‖ ^ 2 = 3 ^ d)
    (hlow : ∀ j, 2 * j < d → (9 : ℤ) ^ (d - 2 * j) ∣ c.coeff j) (j : ℕ) (hj : j < d)
    (hj' : j < (d + 1) / 2 + 2) : (3 : ℤ) ∣ c.coeff j := by
  have hbig : ∀ m i, m < i → Lev ξ (m + 1) (c.coeff i * ξ ^ i) := fun m i h =>
    (lev_term hξ (k := 0) (j := i) (by simp)).mono (by omega)
  have hsmall : ∀ m i, 2 * i < d → m ≤ (d + 1) / 2 + 1 →
      Lev ξ (m + 1) (c.coeff i * ξ ^ i) := fun m i h hm => by
    have h1 := hlow i h
    rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul] at h1
    exact (lev_term hξ (j := i) h1).mono (by omega)
  have h0 : ∀ hlt : (d + 1) / 2 < d, (3 : ℤ) ∣ c.coeff ((d + 1) / 2) := fun hlt =>
    three_dvd_coeff_of_lev hξ hlt hc fun i hi => by
      rcases lt_or_gt_of_ne hi with h | h
      · exact hsmall _ i (by omega) (by omega)
      · exact hbig _ i h
  by_cases h1 : 2 * j < d
  · have h2 := hlow j h1
    exact (dvd_trans (by norm_num) (dvd_pow_self (9 : ℤ) (by omega : d - 2 * j ≠ 0))).trans h2
  · by_cases h2 : j = (d + 1) / 2
    · subst h2; exact h0 hj
    · have h3 : j = (d + 1) / 2 + 1 := by omega
      refine three_dvd_coeff_of_lev hξ hj hc fun i hi => ?_
      rcases lt_or_gt_of_ne hi with h | h
      · by_cases h4 : i = (d + 1) / 2
        · subst h4
          exact (lev_term hξ (k := 1) (j := (d + 1) / 2) (by simpa using h0 (by omega))).mono
            (by omega)
        · exact hsmall _ i (by omega) (by omega)
      · exact hbig _ i h

end JonesFitting
