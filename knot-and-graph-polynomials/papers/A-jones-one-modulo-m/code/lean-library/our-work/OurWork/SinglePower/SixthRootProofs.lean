-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The value of the Jones polynomial at a sixth root of unity for knots with V = 1 modulo m: proof.
-/
import OurWork.SinglePower.SixthRootStatements
import OurWork.Divisibility.Proofs
import Canon.LinkPoly.JonesBranchedCover.Proofs

/-!
# The sixth root of unity and the sharper factor: proof

By `OurWork.mod_factor`, `V = 1 + m (1 - t) (1 - t ^ 3) (1 + t ^ 2) U`.  At `z = exp (π i / 3)` the
factor is `2`, and `U(z) = a z + b` with integers `a`, `b`, so `V(z) = 1 + 2 m (a z + b)`.  By
the library's `LinkPoly.eval_jones_sixthRoot_proved`, `V(z) = ± (i √3) ^ d`.  Comparing real and
imaginary parts gives the statement.
-/

open scoped Manifold
open Polynomial LaurentPolynomial

universe u

namespace OurWork

/-- The value of an integer Laurent polynomial at a root `z` of `X ^ 2 - X + 1` is `a z + b` with
integers `a`, `b`. -/
theorem eval₂_sixthRoot_linear {z : ℂˣ} (hz : (z : ℂ) ^ 2 - z + 1 = 0) (f : ℤ[T;T⁻¹]) :
    ∃ a b : ℤ, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z f = a * z + b := by
  have hinv : (((z⁻¹ : ℂˣ)) : ℂ) = 1 - z :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hz)
  have hpow : ∀ n : ℤ, ∃ a b : ℤ, ((z ^ n : ℂˣ) : ℂ) = a * z + b := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨0, 1, by simp⟩
    | succ i ih =>
      obtain ⟨a, b, h⟩ := ih
      refine ⟨a + b, -a, ?_⟩
      rw [zpow_add_one, Units.val_mul, h]
      push_cast
      linear_combination (a : ℂ) * hz
    | pred i ih =>
      obtain ⟨a, b, h⟩ := ih
      refine ⟨-b, a + b, ?_⟩
      rw [zpow_sub_one, Units.val_mul, h, hinv]
      push_cast
      linear_combination -(a : ℂ) * hz
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨a', b', h'⟩ := hq
    refine ⟨a + a', b + b', ?_⟩
    rw [map_add, h, h']
    push_cast
    ring
  | C_mul_T n c =>
    obtain ⟨a, b, h⟩ := hpow n
    refine ⟨c * a, c * b, ?_⟩
    rw [eval₂_C_mul_T, h]
    push_cast
    simp only [eq_intCast]
    ring

/-- An integer Laurent polynomial that vanishes at a root of `X ^ 2 - X + 1` that is not real is
divisible by `1 - t + t ^ 2`. -/
theorem sixthRoot_factor {z : ℂˣ} (hz : (z : ℂ) ^ 2 - z + 1 = 0) (him : (z : ℂ).im ≠ 0)
    (f : ℤ[T;T⁻¹]) (hf : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z f = 0) :
    ∃ g : ℤ[T;T⁻¹], f = (1 - T 1 + T 1 ^ 2) * g := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  have h0 : aeval (z : ℂ) p = 0 := by
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z) hp
    rw [eval₂_toLaurent, map_mul, hf, zero_mul] at h
    exact h
  obtain ⟨u, hu⟩ := dvd_of_aeval_eq_zero (Q := X ^ 2 - X + 1) (by monicity!) (by compute_degree!)
    him (by simpa using hz) h0
  refine ⟨toLaurent u * T (-(n : ℤ)), ?_⟩
  have h : f = toLaurent p * T (-(n : ℤ)) := by
    rw [hp, mul_T_assoc]
    simp [T_zero]
  rw [h, hu]
  simp only [map_mul, map_add, map_sub, map_pow, toLaurent_X, map_one]
  ring

/-- Comparison of the two expressions for `V(z)`: if `ε (i √3) ^ d = 1 + 2 m (a z + b)` with
`z = 1 / 2 + (√3 / 2) i` and `m ≥ 2`, then `d = 2 j`, `a = 0` and `± 3 ^ j = 1 + 2 m b`. -/
theorem sixthRoot_compare {z : ℂ} (hre : z.re = 1 / 2) (him : z.im = Real.sqrt 3 / 2)
    {m d : ℕ} (hm : 2 ≤ m) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {a b : ℤ}
    (h : ε * (Complex.I * (Real.sqrt 3 : ℂ)) ^ d = 1 + 2 * m * (a * z + b)) :
    a = 0 ∧ ∃ (s : ℤ) (j : ℕ), (s = 1 ∨ s = -1) ∧ d = 2 * j ∧ s * 3 ^ j = 1 + 2 * m * b := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, h3, Complex.I_sq]; ring
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  obtain ⟨e, he, rfl⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ε = e := by
    rcases hε with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  rcases Nat.even_or_odd' d with ⟨j, rfl | rfl⟩
  · have hl : ((e * (-3) ^ j : ℤ) : ℂ) = 1 + 2 * m * (a * z + b) := by
      rw [← h, pow_mul, hsq]; push_cast; ring
    have hi := congrArg Complex.im hl
    have hr := congrArg Complex.re hl
    rw [Complex.intCast_im] at hi
    rw [Complex.intCast_re] at hr
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.one_im,
      Complex.one_re, Complex.natCast_im, Complex.natCast_re, Complex.intCast_im,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, him, hre] at hi hr
    have ha : (a : ℝ) = 0 := by
      have : (m : ℝ) * Real.sqrt 3 * a = 0 := by linear_combination -hi
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero hm0 hs3)
      · exact h
    rw [ha] at hr
    refine ⟨by exact_mod_cast ha, e * (-1) ^ j, j, ?_, rfl, ?_⟩
    · rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ j with h | h <;> simp [h]
    · have hr' : ((e * (-3) ^ j : ℤ) : ℝ) = ((1 + 2 * m * b : ℤ) : ℝ) := by
        rw [hr]; push_cast; ring
      have hr'' : e * (-3) ^ j = 1 + 2 * m * b := by exact_mod_cast hr'
      rw [← hr'', mul_assoc, ← mul_pow]
      norm_num
  · exfalso
    have hl : (((e * (-3) ^ j : ℤ) : ℝ) : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) =
        1 + 2 * m * (a * z + b) := by
      rw [← h, pow_succ, pow_mul, hsq]; push_cast; ring
    have hr := congrArg Complex.re hl
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_im, Complex.natCast_re,
      Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, hre] at hr
    have hr' : ((m * (a + 2 * b) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
      push_cast; linear_combination -hr
    have hr'' : (m : ℤ) * (a + 2 * b) = -1 := by exact_mod_cast hr'
    have hd : (m : ℤ) ∣ 1 := ⟨-(a + 2 * b), by linear_combination hr''⟩
    have := Int.le_of_dvd one_pos hd
    omega

/-- The value of an integer Laurent polynomial at `-1` is an integer. -/
theorem eval₂_neg_one_int (f : ℤ[T;T⁻¹]) :
    ∃ v : ℤ, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1) f = v := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, h⟩ := hp
    obtain ⟨b, h'⟩ := hq
    exact ⟨a + b, by rw [map_add, h, h']; push_cast; rfl⟩
  | C_mul_T n c =>
    rw [eval₂_C_mul_T]
    rcases Int.even_or_odd n with h | h
    · exact ⟨c, by rw [h.neg_one_zpow]; simp⟩
    · exact ⟨-c, by rw [h.neg_one_zpow]; simp⟩

/-- Proof of `OurWork.jones_sixthRoot_of_modEq` (Result 11). -/
theorem jones_sixthRoot_of_modEq_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (hV : ∀ k : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - 1).coeff k) :
    (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        (∃ (ε : ℤ) (j : ℕ), (ε = 1 ∨ ε = -1) ∧ dimH1Mod3 M = 2 * j ∧
          eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _))
            (LinkPoly.jones P o) = ((ε * 3 ^ j : ℤ) : ℂ) ∧
          2 * (m : ℤ) ∣ ε * 3 ^ j - 1) ∧
        (3 ∣ m → dimH1Mod3 M = 0) ∧
        (dimH1Mod3 M = 0 →
          (∃ U : ℤ[T;T⁻¹], (∀ k : ℤ, Odd k → U.coeff k = 0) ∧
            LinkPoly.jones P o = 1 + (m : ℤ[T;T⁻¹]) *
              ((1 - T 2) * (1 - T 6) * (1 + T 4) * (1 - T 2 + T 4)) * U) ∧
          ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 24 * (m : ℤ) ∣ (orderTorsionH1 M : ℤ) - s) := by
  obtain ⟨w, hw, h1, hd, ⟨ω, hω, h3⟩, hI⟩ := knot_values K P o hP
  have hmod : ∀ k : ℤ, (m : ℤ) ∣ (w - 1).coeff k := by
    intro k
    have h := hV (2 * k)
    rw [← hw, ← map_one subst2, ← map_sub, coeff_subst2, if_pos (even_two_mul k)] at h
    have hk : 2 * k / 2 = k := by omega
    rwa [hk] at h
  obtain ⟨U, hU⟩ := mod_factor w h1 hd ω hω h3 m hm hmod hI
  -- the point `z = exp (π i / 3)`
  obtain ⟨z, hz⟩ : ∃ z : ℂˣ, z =
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _)) ^ 2 := ⟨_, rfl⟩
  have hzexp : (z : ℂ) = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
    rw [hz, Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hre : (z : ℂ).re = 1 / 2 := by
    rw [hzexp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have him : (z : ℂ).im = Real.sqrt 3 / 2 := by
    rw [hzexp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have him0 : (z : ℂ).im ≠ 0 := by rw [him]; positivity
  have hzeq : (z : ℂ) ^ 2 - z + 1 = 0 := by
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, hre, him, Complex.one_re,
        Complex.zero_re]
      linear_combination (-1 / 4 : ℝ) * hs
    · simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, hre, him, Complex.one_im,
        Complex.zero_im]
      ring
  obtain ⟨a, b, hab⟩ := eval₂_sixthRoot_linear hzeq U
  have hVz : LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _))
      (LinkPoly.jones P o) = 1 + 2 * m * (a * z + b) := by
    rw [← hw, eval₂_subst2, ← hz, hU]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, map_natCast, eval₂_T, zpow_one, hab]
    linear_combination ((m : ℂ) * (a * z + b) *
      ((z : ℂ) ^ 4 - 2 * z - 1)) * hzeq
  have h6 := LinkPoly.eval_jones_sixthRoot_proved.{u} (le_refl 1) K P o hP
  refine ⟨h6.1, fun M _ p hp => ?_⟩
  obtain ⟨ε, hε, hεV⟩ := h6.2 M p hp
  rw [Nat.sub_self, pow_zero, mul_one] at hεV
  have hcmp := hεV.symm.trans hVz
  obtain ⟨ha, s, j, hs, hdj, hsj⟩ := sixthRoot_compare hre him hm hε hcmp
  change dimH1Mod3 M = 2 * j at hdj
  refine ⟨⟨s, j, hs, hdj, ?_, ⟨b, by rw [hsj]; ring⟩⟩, ?_, ?_⟩
  · rw [hVz, hsj, ha]
    push_cast
    ring
  · rintro ⟨c, hc⟩
    rw [hdj]
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]
    · exfalso
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have : (3 : ℤ) ∣ 1 := ⟨s * 3 ^ i - 2 * c * b, by
        rw [hc] at hsj
        push_cast at hsj
        rw [pow_succ] at hsj
        linear_combination -hsj⟩
      omega
  · intro hd0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hsj
    -- `± 1 = 1 + 2 m b` forces `b = 0`
    have hb : b = 0 := by
      have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
      rcases hs with h | h <;> rw [h] at hsj
      · have : (m : ℤ) * b = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · omega
        · exact h
      · exfalso
        have hd : (m : ℤ) ∣ 1 := ⟨-b, by linarith⟩
        have := Int.le_of_dvd one_pos hd
        omega
    obtain ⟨g, hg⟩ := sixthRoot_factor hzeq him0 U (by rw [hab, ha, hb]; simp)
    refine ⟨⟨subst2 g, coeff_subst2_odd g, ?_⟩, ?_⟩
    · rw [← hw, hU, hg]
      simp only [map_add, map_mul, map_sub, map_pow, map_one, map_natCast, subst2_T, mul_one, T_pow]
      norm_num
      ring
    · -- the value at `t = -1`
      have h0 := (LinkPoly.eval_jones_neg_one_of_knot_proved.{u} K P o hP
        (Units.mk0 Complex.I Complex.I_ne_zero) (by simp)).2.2.2 M p hp
      have hdet := h0.2
      have hI2 : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 2 = (-1 : ℂˣ) := by ext; simp
      obtain ⟨v, hv⟩ := eval₂_neg_one_int g
      rw [← hw, eval₂_subst2, hI2, hU, hg] at hdet
      have hval : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)
          (1 + (m : ℤ[T;T⁻¹]) * ((1 - T 1) * (1 - T 1 ^ 3) * (1 + T 1 ^ 2)) *
            ((1 - T 1 + T 1 ^ 2) * g)) = (((1 + 24 * m * v : ℤ) : ℝ) : ℂ) := by
        simp only [map_add, map_mul, map_sub, map_pow, map_one, map_natCast, eval₂_T, zpow_one, hv,
          Units.val_neg, Units.val_one]
        push_cast
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs] at hdet
      have hdet' : (orderTorsionH1 M : ℤ) = |1 + 24 * m * v| := by exact_mod_cast hdet
      rw [hdet']
      rcases abs_choice (1 + 24 * (m : ℤ) * v) with h | h <;> rw [h]
      · exact ⟨1, Or.inl rfl, v, by ring⟩
      · exact ⟨-1, Or.inr rfl, -v, by ring⟩

end OurWork
