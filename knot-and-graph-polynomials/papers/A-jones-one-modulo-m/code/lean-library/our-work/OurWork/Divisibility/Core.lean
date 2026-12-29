-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The two algebraic statements behind the divisibility theorem, for a Laurent polynomial `w` in
`t` that has the special values of the Jones polynomial of a knot.
-/
import OurWork.Divisibility.Algebra

/-!
# The algebraic core

Let `w` be an integer Laurent polynomial in `t` (written `T`) with `w(1) = 1`, first moment
`0` (that is `w'(1) = 0`) and `w(ω) = 1` at a primitive cube root of unity `ω`.

* `OurWork.core_factor`: then `w = 1 + (1 - t) (1 - t ^ 3) W` for an integer Laurent
  polynomial `W` (Jones 1987, Proposition 12.5, from these three values).
* `OurWork.mod_factor`: if moreover `m ≥ 2` divides every coefficient of `w - 1` and `w(i)` is
  `1`, `-1` or `0`, then `w = 1 + m (1 - t) (1 - t ^ 3) (1 + t ^ 2) U` for an integer Laurent
  polynomial `U` (Theorem 6.1 of our draft).
-/

open Polynomial LaurentPolynomial

namespace OurWork

/-- The polynomial `p` with `toLaurent p = (w - 1) * T n`, and what the hypotheses on `w` say
about it: `p(1) = 0`, `p'(1) = 0`, `p(ω) = 0`, so `p = F₁ * q`. -/
theorem exists_F₁_mul (w : ℤ[T;T⁻¹]) (h1 : eval₂ (Int.castRingHom ℂ) 1 w = 1)
    (hd : moment w = 0) (ω : ℂˣ) (hω : IsCubeRoot ω) (h3 : eval₂ (Int.castRingHom ℂ) ω w = 1) :
    ∃ (n : ℕ) (q : ℤ[X]), toLaurent (F₁ * q) = (w - 1) * T n := by
  obtain ⟨n, p, hp⟩ := exists_T_pow (w - 1)
  -- the value of `p` at a complex unit `y`
  have hval : ∀ y : ℂˣ, Polynomial.eval₂ (Int.castRingHom ℂ) (y : ℂ) p =
      (eval₂ (Int.castRingHom ℂ) y w - 1) * ((y : ℂ) ^ n) := by
    intro y
    rw [← eval₂_toLaurent (Int.castRingHom ℂ) y p, hp, map_mul, map_sub, map_one, eval₂_T]
    simp
  have htot : total (w - 1) = 0 := by
    have h := eval₂_one_eq_total (w - 1)
    rw [map_sub, map_one, h1, sub_self] at h
    exact_mod_cast h.symm
  have hp0 : p.eval 1 = 0 := by
    have h := hval 1
    rw [h1, sub_self, zero_mul, Units.val_one, eval₂_at_one] at h
    have h' : ((p.eval 1 : ℤ) : ℂ) = 0 := h
    exact_mod_cast h'
  have hp1 : (derivative p).eval 1 = 0 := by
    rw [← moment_toLaurent, hp, moment_mul_T, htot, mul_zero, add_zero, sub_eq_add_neg,
      moment_add]
    have : moment (-1) = 0 := by
      have : (-1 : ℤ[T;T⁻¹]) = LaurentPolynomial.C (-1) * T 0 := by simp [T_zero]
      rw [this, moment_C_mul_T]
      simp
    rw [this, hd, add_zero]
  obtain ⟨q₁, hq₁⟩ := X_sub_one_sq_dvd hp0 hp1
  have hωp : aeval (ω : ℂ) p = 0 := by
    rw [aeval_def, algebraMap_int_eq, hval, h3, sub_self, zero_mul]
  have hωq : aeval (ω : ℂ) q₁ = 0 := by
    rw [hq₁, map_mul] at hωp
    rcases mul_eq_zero.mp hωp with h | h
    · exfalso
      simp only [map_pow, map_sub, aeval_X, map_one] at h
      have h' : (ω : ℂ) - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp h
      have : (ω : ℂ).im = 0 := by rw [sub_eq_zero.mp h']; simp
      exact hω.2 this
    · exact h
  have hQ : (X ^ 2 + X + 1 : ℤ[X]).Monic := by monicity!
  have hQdeg : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hQω : aeval (ω : ℂ) (X ^ 2 + X + 1 : ℤ[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_one]
    exact hω.1
  obtain ⟨q, hq⟩ := dvd_of_aeval_eq_zero hQ hQdeg hω.2 hQω hωq
  refine ⟨n, q, ?_⟩
  rw [← hp, hq₁, hq, F₁, mul_assoc]

/-- Every `w` with `w(1) = 1`, `w'(1) = 0` and `w(ω) = 1` is `1 + (1 - t) (1 - t ^ 3) W`. -/
theorem core_factor (w : ℤ[T;T⁻¹]) (h1 : eval₂ (Int.castRingHom ℂ) 1 w = 1)
    (hd : moment w = 0) (ω : ℂˣ) (hω : IsCubeRoot ω) (h3 : eval₂ (Int.castRingHom ℂ) ω w = 1) :
    ∃ W : ℤ[T;T⁻¹], w = 1 + (1 - T 1) * (1 - T 1 ^ 3) * W := by
  obtain ⟨n, q, hq⟩ := exists_F₁_mul w h1 hd ω hω h3
  refine ⟨toLaurent q * T (-(n : ℤ)), ?_⟩
  have h : w - 1 = toLaurent (F₁ * q) * T (-(n : ℤ)) := by
    rw [hq, mul_T_assoc]
    simp [T_zero]
  rw [map_mul, toLaurent_F₁] at h
  calc w = 1 + (w - 1) := by ring
    _ = _ := by rw [h]; ring

/-- The value of an integer polynomial at `i` is `a i + b` with integers `a`, `b`. -/
theorem aeval_I_eq (q : ℤ[X]) : ∃ a b : ℤ, aeval Complex.I q = a * Complex.I + b := by
  have hQ : (X ^ 2 + 1 : ℤ[X]).Monic := by monicity!
  have hQI : aeval Complex.I (X ^ 2 + 1 : ℤ[X]) = 0 := by simp
  rw [← aeval_modByMonic_eq_self_of_root hQI, modByMonic_eq_linear hQ (by compute_degree!) q,
    aeval_linear]
  exact ⟨_, _, rfl⟩

/-- Theorem 6.1, algebraic form: if moreover `m ≥ 2` divides every coefficient of `w - 1` and
`w(i)` is `1`, `-1` or `0`, then `w = 1 + m (1 - t) (1 - t ^ 3) (1 + t ^ 2) U`. -/
theorem mod_factor (w : ℤ[T;T⁻¹]) (h1 : eval₂ (Int.castRingHom ℂ) 1 w = 1)
    (hd : moment w = 0) (ω : ℂˣ) (hω : IsCubeRoot ω) (h3 : eval₂ (Int.castRingHom ℂ) ω w = 1)
    (m : ℕ) (hm : 2 ≤ m) (hmod : ∀ k, (m : ℤ) ∣ (w - 1).coeff k)
    (hI : eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) w = 1 ∨
      eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) w = -1 ∨
      eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) w = 0) :
    ∃ U : ℤ[T;T⁻¹], w = 1 + (m : ℤ[T;T⁻¹]) * ((1 - T 1) * (1 - T 1 ^ 3) * (1 + T 1 ^ 2)) * U := by
  obtain ⟨n, q, hq⟩ := exists_F₁_mul w h1 hd ω hω h3
  -- `m` divides the coefficients of `F₁ * q`, hence those of `q`
  have hpm : ∀ k, (m : ℤ) ∣ (F₁ * q).coeff k := by
    intro k
    rw [← coeff_toLaurent_natCast, hq]
    -- the coefficient of `(w - 1) * T n` at `k` is that of `w - 1` at `k - n`
    have : ((w - 1) * T n).coeff (k : ℤ) = (w - 1).coeff ((k : ℤ) - n) := by
      rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
    rw [this]
    exact hmod _
  have hqm := dvd_coeff_of_monic_mul F₁_monic hm hpm
  obtain ⟨q₃, hq₃⟩ := (C_dvd_iff_dvd_coeff (m : ℤ) q).mpr hqm
  -- the value at `i`
  set I' : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hvalI : (eval₂ (Int.castRingHom ℂ) I' w - 1) * Complex.I ^ n =
      2 * m * aeval Complex.I q₃ := by
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) I') hq
    rw [eval₂_toLaurent, map_mul, map_sub, map_one, eval₂_T] at h
    rw [show ((I' ^ (n : ℤ) : ℂˣ) : ℂ) = Complex.I ^ n by simp [I']] at h
    rw [← h, hq₃]
    simp only [F₁, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_add, Polynomial.eval₂_one,
      aeval_def, algebraMap_int_eq, I', Units.val_mk0, eq_intCast, Int.cast_one, Int.cast_natCast,
      Polynomial.eval₂_natCast]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.I ^ 2 - Complex.I - 1) * (m : ℂ) *
      (Polynomial.eval₂ (Int.castRingHom ℂ) Complex.I q₃) * hI2
  obtain ⟨a, b, hab⟩ := aeval_I_eq q₃
  have hzero : aeval Complex.I q₃ = 0 := by
    have hns : Complex.normSq (aeval Complex.I q₃) = a ^ 2 + b ^ 2 := by
      rw [hab, Complex.normSq_apply]
      simp
      ring
    have hlhs := congrArg Complex.normSq hvalI
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, hns, map_pow,
      Complex.normSq_I, one_pow, mul_one, Complex.normSq_ofNat, Complex.normSq_natCast] at hlhs
    -- `hlhs`: `|w(i) - 1| ^ 2 = 4 m ^ 2 (a ^ 2 + b ^ 2)`, and the left side is `0`, `4` or `1`
    have hL : ∃ L : ℤ, L ≤ 4 ∧ (L : ℝ) = Complex.normSq
        (eval₂ (Int.castRingHom ℂ) I' w - 1) := by
      rcases hI with h | h | h <;> rw [h]
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨4, le_refl _, by rw [Complex.normSq_apply]; norm_num⟩
      · exact ⟨1, by norm_num, by simp⟩
    obtain ⟨L, hL4, hLeq⟩ := hL
    rw [← hLeq] at hlhs
    have hint : L = 2 * 2 * ((m : ℤ) * m) * (a ^ 2 + b ^ 2) := by exact_mod_cast hlhs
    have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have hs : a ^ 2 + b ^ 2 = 0 := by
      by_contra hne
      have hpos : 1 ≤ a ^ 2 + b ^ 2 := by
        have := lt_of_le_of_ne (by positivity : 0 ≤ a ^ 2 + b ^ 2) (Ne.symm hne)
        omega
      nlinarith
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [hab, ha, hb]
    simp
  have hdvd := dvd_of_aeval_eq_zero (Q := X ^ 2 + 1) (by monicity!) (by compute_degree!)
    (z := Complex.I) (by simp) (by simp) hzero
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨toLaurent u * T (-(n : ℤ)), ?_⟩
  have h : w - 1 = toLaurent (F₁ * q) * T (-(n : ℤ)) := by
    rw [hq, mul_T_assoc]
    simp [T_zero]
  rw [hq₃, hu] at h
  simp only [map_mul, toLaurent_F₁, map_add, map_pow, toLaurent_X, map_one,
    map_natCast] at h
  calc w = 1 + (w - 1) := by ring
    _ = _ := by rw [h]; ring

end OurWork
