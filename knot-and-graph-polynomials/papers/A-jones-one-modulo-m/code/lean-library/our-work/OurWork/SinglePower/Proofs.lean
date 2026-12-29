-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Knots whose Jones polynomial is a single power of t modulo m: proofs.
-/
import OurWork.SinglePower.Statements
import OurWork.SinglePower.Core
import OurWork.Divisibility.Proofs

/-!
# Jones polynomials that are a single power of `t` modulo `m`: proofs

`OurWork.knot_values` (from the library's results on special values) supplies the hypotheses of
`OurWork.single_power_core`.
-/

open scoped Manifold
open LaurentPolynomial

namespace OurWork

/-- The square of `exp (π i / 4)` is `i`. -/
theorem unit_exp_sq_eq_I :
    (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _)) ^ 2 =
      Units.mk0 Complex.I Complex.I_ne_zero := by
  ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [← Complex.exp_nat_mul]
  have h2 : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_pi_div_two_mul_I]

/-- Both conclusions at once: `6 m` divides `k`, and `V(i) = i ^ k`. -/
theorem single_power_aux
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j) :
    6 * (m : ℤ) ∣ k ∧ eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
      (LinkPoly.jones P o) = Complex.I ^ k := by
  obtain ⟨w, hw, h1, hd, ⟨ω, hω, h3⟩, hI⟩ := knot_values K P o hP
  rw [← hw, eval₂_subst2, unit_exp_sq_eq_I]
  refine single_power_core w h1 hd ω hω h3 ?_ m hm k fun j => ?_
  · rcases hI with h | h | h <;> rw [h] <;> simp
  · have h := hV (2 * j)
    rw [← hw, ← subst2_T, ← map_sub, coeff_subst2, if_pos (even_two_mul j)] at h
    have hj : 2 * j / 2 = j := by omega
    rwa [hj] at h

/-- Proof of `OurWork.six_mul_dvd_of_jones_single_power` (Result 16). -/
theorem six_mul_dvd_of_jones_single_power_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j) :
    6 * (m : ℤ) ∣ k :=
  (single_power_aux K P o hP m hm k hV).1

/-- Proof of `OurWork.eval_I_of_jones_single_power`. -/
theorem eval_I_of_jones_single_power_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j) :
    (Even m → eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
        (LinkPoly.jones P o) = 1) ∧
      (Odd m → eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
        (LinkPoly.jones P o) = (-1 : ℂ) ^ (k / (6 * (m : ℤ)))) := by
  obtain ⟨⟨j, hj⟩, hval⟩ := single_power_aux K P o hP m hm k hV
  have hpow : Complex.I ^ k = ((-1 : ℂ) ^ (3 * m)) ^ j := by
    rw [hj, ← Complex.I_sq, ← pow_mul, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [hval, hpow]
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [(he.mul_left 3).neg_one_pow, one_zpow]
  · have h3 : Odd 3 := ⟨1, rfl⟩
    rw [(h3.mul ho).neg_one_pow, hj, Int.mul_ediv_cancel_left _ (by omega)]

/-- Proof of `OurWork.eq_zero_of_jones_eq_power`: `6 m` divides `k` for `m = |k| + 2`. -/
theorem eq_zero_of_jones_eq_power_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (k : ℤ) (hV : LinkPoly.jones P o = T (2 * k)) : k = 0 := by
  have h := six_mul_dvd_of_jones_single_power_proved K P o hP (k.natAbs + 2) (by omega) k
    (fun j => by rw [hV, sub_self]; simp)
  refine Int.eq_zero_of_abs_lt_dvd h ?_
  push_cast
  have := abs_nonneg k
  linarith

end OurWork
