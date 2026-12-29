-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Proofs of the statements in `Statements.lean`.
-/
import OurWork.SinglePower.Proofs
import OurWork.Certificates.Proofs
import OurWork.Certificates.Proofs18

open scoped Manifold
open LaurentPolynomial Diagram

namespace OurWork

open Knot.Link.JonesPolynomialSanity (jonesPolynomial_eq_jones)

/-- From a knot in `ℝ³` to a knot in the 3-sphere with a diagram. -/
theorem attained_of_exists (m : ℕ) (k : ℤ)
    (h : ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j := by
  obtain ⟨J, hJ⟩ := h
  obtain ⟨P, o, h⟩ := PD.exists_isDiagramOf_link J
  rw [jonesPolynomial_eq_jones J P o h] at hJ
  exact ⟨J.toSphere, P, o, ⟨J, Knot.Link.IsotopicB.refl _, h⟩, hJ⟩

/-- The connected sum of `n` copies, with the same modulus. -/
theorem exists_jones_T_copies (m n : ℕ) (k : ℤ)
    (h : ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) :
    ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * (k * n))).coeff j := by
  obtain ⟨J, hJ⟩ := h
  obtain ⟨S, hS⟩ := Knot.exists_isIteratedConnectedSum (List.replicate n J)
  refine ⟨S, (dvd_coeff_iff _ _).mpr ?_⟩
  have hT : (T (2 * (k * n)) : ℤ[T;T⁻¹]) = T (2 * k) ^ n := by
    rw [T_pow]
    congr 1
    ring
  rw [jonesPolynomial_of_isIteratedConnectedSum J n S hS, hT]
  exact ((dvd_coeff_iff _ _).mp hJ).trans (sub_dvd_pow_sub_pow _ _ n)

/-- The mirror image has the opposite exponent. -/
theorem exists_jones_T_mirror (m : ℕ) (k : ℤ)
    (h : ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) :
    ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * (-k))).coeff j := by
  obtain ⟨J, hJ⟩ := h
  refine ⟨J.mirror, (dvd_coeff_iff _ _).mpr ?_⟩
  obtain ⟨g, hg⟩ := (dvd_coeff_iff _ _).mp hJ
  refine ⟨invert g, ?_⟩
  rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_mirror, mul_neg, ← invert_T, ← map_sub, hg,
    map_mul, map_intCast]

/-- Proof of `OurWork.exists_jones_T_mod_mul`. -/
theorem exists_jones_T_mod_mul_proved (m p : ℕ) (hp : p ∣ m) (k : ℤ)
    (h : ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) :
    ∃ J : Knot3, ∀ j : ℤ, ((m * p : ℕ) : ℤ) ∣ (J.jonesPolynomial - T (2 * (k * p))).coeff j := by
  obtain ⟨J, hJ⟩ := h
  obtain ⟨⟨S, hS⟩, hall⟩ := jones_iteratedConnectedSum_proved J m p hp k hJ
  exact ⟨S, hall S hS⟩

/-- Proof of `OurWork.exists_jones_T_two_pow`. -/
theorem exists_jones_T_two_pow_proved (a : ℕ) (ha : 1 ≤ a) :
    ∃ J : Knot3, ∀ j : ℤ, ((2 ^ a : ℕ) : ℤ) ∣ (J.jonesPolynomial - T (2 * (6 * ((2 ^ a : ℕ) : ℤ)))).coeff j := by
  induction a, ha using Nat.le_induction with
  | base =>
    obtain ⟨K, P, o, ⟨J, -, hJ⟩, h⟩ := six_mul_attained_two_proved
    refine ⟨J, ?_⟩
    rw [jonesPolynomial_eq_jones J P o hJ]
    simpa using h
  | succ a ha ih =>
    obtain ⟨J, hJ⟩ := exists_jones_T_mod_mul_proved (2 ^ a) 2 (dvd_pow_self 2 (by omega)) _ ih
    refine ⟨J, ?_⟩
    rw [pow_succ, show 6 * ((2 ^ a * 2 : ℕ) : ℤ) = 6 * ((2 ^ a : ℕ) : ℤ) * ((2 : ℕ) : ℤ) by
      push_cast; ring]
    exact hJ

/-- Proof of `OurWork.exists_jones_T_three_pow`. -/
theorem exists_jones_T_three_pow_proved (a : ℕ) (ha : 1 ≤ a) :
    ∃ J : Knot3, ∀ j : ℤ, ((3 ^ a : ℕ) : ℤ) ∣ (J.jonesPolynomial - T (2 * (6 * ((3 ^ a : ℕ) : ℤ)))).coeff j := by
  induction a, ha using Nat.le_induction with
  | base =>
    obtain ⟨K, P, o, ⟨J, -, hJ⟩, h⟩ := six_mul_attained_three_proved
    refine ⟨J, ?_⟩
    rw [jonesPolynomial_eq_jones J P o hJ]
    simpa using h
  | succ a ha ih =>
    obtain ⟨J, hJ⟩ := exists_jones_T_mod_mul_proved (3 ^ a) 3 (dvd_pow_self 3 (by omega)) _ ih
    refine ⟨J, ?_⟩
    rw [pow_succ, show 6 * ((3 ^ a * 3 : ℕ) : ℤ) = 6 * ((3 ^ a : ℕ) : ℤ) * ((3 : ℕ) : ℤ) by
      push_cast; ring]
    exact hJ

/-- Proof of `OurWork.six_mul_attained_two_pow`. -/
theorem six_mul_attained_two_pow_proved (a : ℕ) (ha : 1 ≤ a) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((2 ^ a : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * ((2 ^ a : ℕ) : ℤ)))).coeff j := by
  exact attained_of_exists _ _ (exists_jones_T_two_pow_proved a ha)

/-- Proof of `OurWork.six_mul_attained_three_pow`. -/
theorem six_mul_attained_three_pow_proved (a : ℕ) (ha : 1 ≤ a) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((3 ^ a : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * ((3 ^ a : ℕ) : ℤ)))).coeff j := by
  exact attained_of_exists _ _ (exists_jones_T_three_pow_proved a ha)

/-- Proof of `OurWork.exists_jones_T_mod_iff`. -/
theorem exists_jones_T_mod_iff_proved (m a : ℕ) (ha : 1 ≤ a) (hm : m = 2 ^ a ∨ m = 3 ^ a) (k : ℤ) :
    (∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) ↔
      6 * (m : ℤ) ∣ k := by
  have hm2 : 2 ≤ m := by
    rcases hm with rfl | rfl
    · exact (Nat.le_self_pow (by omega) 2)
    · exact le_trans (by norm_num) (Nat.le_self_pow (n := a) (by omega) 3)
  have h6 : ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * (6 * (m : ℤ)))).coeff j := by
    rcases hm with rfl | rfl
    · exact exists_jones_T_two_pow_proved a ha
    · exact exists_jones_T_three_pow_proved a ha
  constructor
  · rintro ⟨J, hJ⟩
    obtain ⟨P, o, h⟩ := PD.exists_isDiagramOf_link J
    rw [jonesPolynomial_eq_jones J P o h] at hJ
    exact six_mul_dvd_of_jones_single_power_proved J.toSphere P o
      ⟨J, Knot.Link.IsotopicB.refl _, h⟩ m hm2 k hJ
  · rintro ⟨c, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
    · exact exists_jones_T_copies m n _ h6
    · rw [mul_neg]
      exact exists_jones_T_mirror m _ (exists_jones_T_copies m n _ h6)

end OurWork
