-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The algebra behind the theorem on single powers of t modulo m.
-/
import OurWork.Divisibility.Core

/-!
# Single powers modulo `m`: the algebraic core

Let `w` be an integer Laurent polynomial in `t` with `w(1) = 1`, `w'(1) = 0`, `w(ω) = 1`,
`|w(i)| ≤ 1`, and suppose `m ≥ 2` divides every coefficient of `w - t ^ k`.  Then
`(w - t ^ k) t ^ n = m (t - 1) q(t)` with `q` an integer polynomial, and the derivative at `1`
gives `k = - m q(1)`.  At `z = i` and `z = ω` the left side has absolute value at most `2`, while
`|m (z - 1)| ≥ 2 √2`; the values of `q` there are `0` or have absolute value at least `1`, so they
are `0`.  Hence `t ^ 2 + 1` and `t ^ 2 + t + 1` divide `q`, and `2` and `3` divide `q(1)`.
-/

open Polynomial LaurentPolynomial

namespace OurWork

/-- Real and imaginary part of a root of `X ^ 2 + c X + 1` that is not real. -/
theorem re_im_of_root {c : ℤ} {z : ℂ} (hz : z ^ 2 + c * z + 1 = 0) (him : z.im ≠ 0) :
    2 * z.re = -c ∧ z.re ^ 2 + z.im ^ 2 = 1 := by
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero] at h1 h2
  have h3 : 2 * z.re = -c := by
    have : z.im * (2 * z.re + c) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h him
    · linarith
  refine ⟨h3, ?_⟩
  linear_combination (-1 : ℝ) * h1 + z.re * h3

/-- Let `z` be a root of `X ^ 2 + c X + 1` that is not real, with `c ≥ 0`.  If a number of the
form `(v - z ^ k) z ^ n` with `|v| ≤ 1` equals `m (z - 1) q(z)` for an integer polynomial `q` and
`m ≥ 2`, then `X ^ 2 + c X + 1` divides `q`. -/
theorem quadratic_dvd {c : ℤ} (hc : 0 ≤ c) {z : ℂˣ} (hz : (z : ℂ) ^ 2 + c * z + 1 = 0)
    (him : (z : ℂ).im ≠ 0) {v : ℂ} (hv : ‖v‖ ≤ 1) {m : ℕ} (hm : 2 ≤ m) {k : ℤ} {n : ℕ} {q : ℤ[X]}
    (h : (v - (z : ℂ) ^ k) * (z : ℂ) ^ n = m * (((z : ℂ) - 1) * aeval (z : ℂ) q)) :
    X ^ 2 + Polynomial.C c * X + 1 ∣ q := by
  have hQ : (X ^ 2 + Polynomial.C c * X + 1 : ℤ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + Polynomial.C c * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hQz : aeval (z : ℂ) (X ^ 2 + Polynomial.C c * X + 1 : ℤ[X]) = 0 := by simpa using hz
  refine dvd_of_aeval_eq_zero hQ hdeg him hQz ?_
  obtain ⟨hre, hns⟩ := re_im_of_root hz him
  have hnz : ‖(z : ℂ)‖ = 1 := by
    have : ‖(z : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  -- the value of `q` is `a z + b`
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, aeval (z : ℂ) q = a * z + b := by
    rw [← aeval_modByMonic_eq_self_of_root hQz, modByMonic_eq_linear hQ hdeg q, aeval_linear]
    exact ⟨_, _, rfl⟩
  have hq : Complex.normSq (aeval (z : ℂ) q) = ((a ^ 2 - c * a * b + b ^ 2 : ℤ) : ℝ) := by
    rw [hab, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
    push_cast
    linear_combination (a : ℝ) ^ 2 * hns + (a : ℝ) * b * hre
  have hz1 : Complex.normSq ((z : ℂ) - 1) = 2 + c := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    linear_combination hns - hre
  have hleft : ‖(v - (z : ℂ) ^ k) * (z : ℂ) ^ n‖ ≤ 2 := by
    rw [norm_mul, norm_pow, hnz, one_pow, mul_one]
    calc ‖v - (z : ℂ) ^ k‖ ≤ ‖v‖ + ‖(z : ℂ) ^ k‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_zpow, hnz, one_zpow]; linarith
      _ = 2 := by norm_num
  have hsq : (m : ℝ) * m * ((2 + c) * ((a ^ 2 - c * a * b + b ^ 2 : ℤ) : ℝ)) ≤ 4 := by
    rw [← hq, ← hz1, ← Complex.normSq_natCast, ← Complex.normSq_mul, ← Complex.normSq_mul, ← h,
      Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ((v - (z : ℂ) ^ k) * (z : ℂ) ^ n)]
  have hs0 : (0 : ℤ) ≤ a ^ 2 - c * a * b + b ^ 2 := by
    have := Complex.normSq_nonneg (aeval (z : ℂ) q)
    rw [hq] at this
    exact_mod_cast this
  have hint : (m : ℤ) * m * ((2 + c) * (a ^ 2 - c * a * b + b ^ 2)) ≤ 4 := by exact_mod_cast hsq
  have hs : a ^ 2 - c * a * b + b ^ 2 = 0 := by
    by_contra hne
    have h1 : 1 ≤ a ^ 2 - c * a * b + b ^ 2 := by omega
    have h2 : (4 : ℤ) ≤ (m : ℤ) * m := by
      have : (2 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith
    have h3 : (2 : ℤ) ≤ (2 + c) * (a ^ 2 - c * a * b + b ^ 2) := by nlinarith
    nlinarith
  rw [hs, Int.cast_zero] at hq
  exact Complex.normSq_eq_zero.mp hq

/-- The algebraic form of Result 16: `6 m` divides `k`, and `w(i) = i ^ k`. -/
theorem single_power_core (w : ℤ[T;T⁻¹]) (h1 : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 w = 1)
    (hd : moment w = 0) (ω : ℂˣ) (hω : IsCubeRoot ω)
    (h3 : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ω w = 1)
    (hI : ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 Complex.I Complex.I_ne_zero) w‖ ≤ 1)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (hmod : ∀ j, (m : ℤ) ∣ (w - T k).coeff j) :
    6 * (m : ℤ) ∣ k ∧ LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 Complex.I Complex.I_ne_zero) w = Complex.I ^ k := by
  obtain ⟨n, p, hp⟩ := exists_T_pow (w - T k)
  have hpm : ∀ j, (m : ℤ) ∣ p.coeff j := by
    intro j
    have key : ∀ f : ℤ[T;T⁻¹], (f * T n).coeff (j : ℤ) = f.coeff ((j : ℤ) - n) := by
      intro f
      rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
    rw [← coeff_toLaurent_natCast, hp, key]
    exact hmod _
  obtain ⟨p₁, rfl⟩ := (C_dvd_iff_dvd_coeff (m : ℤ) p).mpr hpm
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have htT : total (T k) = 1 := by simpa using total_C_mul_T 1 k
  have hmT : moment (T k) = k := by simpa using moment_C_mul_T 1 k
  have hval : ∀ y : ℂˣ, (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) y w - (y : ℂ) ^ k) *
      (y : ℂ) ^ n = m * aeval (y : ℂ) p₁ := by
    intro y
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) y) hp
    rw [eval₂_toLaurent, map_mul, map_sub, eval₂_T, eval₂_T, Polynomial.eval₂_mul,
      Polynomial.eval₂_C] at h
    simpa [aeval_def] using h.symm
  have hp1 : p₁.eval 1 = 0 := by
    have h := hval 1
    rw [h1, Units.val_one, one_zpow, sub_self, zero_mul] at h
    have h' : aeval (1 : ℂ) p₁ = 0 := by
      rcases mul_eq_zero.mp h.symm with h | h
      · exact absurd (by exact_mod_cast h) hm0
      · exact h
    rw [aeval_def, eval₂_at_one] at h'
    have h'' : ((p₁.eval 1 : ℤ) : ℂ) = 0 := h'
    exact_mod_cast h''
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hp1
  have htot : total (w - T k) = 0 := by
    have h := eval₂_one_eq_total (w - T k)
    rw [map_sub, h1, eval₂_T] at h
    have h' : ((total (w - T k) : ℤ) : ℂ) = 0 := by rw [← h]; simp
    exact_mod_cast h'
  have hmom : moment (w - T k) = -k := by
    have h := moment_add (w - T k) (T k)
    rw [sub_add_cancel, hd, hmT] at h
    omega
  -- the derivative at `1`
  have hk : k = -(m * q.eval 1) := by
    have h := congrArg moment hp
    rw [moment_toLaurent, moment_mul_T, htot, hmom] at h
    simp [derivative_mul] at h
    omega
  have hval' : ∀ y : ℂˣ, (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) y w - (y : ℂ) ^ k) *
      (y : ℂ) ^ n = m * (((y : ℂ) - 1) * aeval (y : ℂ) q) := by
    intro y
    rw [hval y, map_mul]
    simp
  have hdI := quadratic_dvd (c := 0) le_rfl (z := Units.mk0 Complex.I Complex.I_ne_zero)
    (by simp) (by simp) hI hm (hval' _)
  have hdω := quadratic_dvd (c := 1) zero_le_one (z := ω) (by simpa using hω.1) hω.2
    (by rw [h3, norm_one]) hm (hval' ω)
  have h2 : (2 : ℤ) ∣ q.eval 1 := by
    obtain ⟨r, hr⟩ := hdI
    exact ⟨r.eval 1, by rw [hr]; simp⟩
  have h3' : (3 : ℤ) ∣ q.eval 1 := by
    obtain ⟨r, hr⟩ := hdω
    exact ⟨r.eval 1, by rw [hr]; simp⟩
  constructor
  · obtain ⟨s, hs⟩ : (6 : ℤ) ∣ q.eval 1 := by omega
    exact ⟨-s, by rw [hk, hs]; ring⟩
  · have h := hval' (Units.mk0 Complex.I Complex.I_ne_zero)
    obtain ⟨r, hr⟩ := hdI
    have hq0 : aeval Complex.I q = 0 := by rw [hr]; simp
    rw [Units.val_mk0, hq0, mul_zero, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (pow_ne_zero _ Complex.I_ne_zero)

end OurWork
