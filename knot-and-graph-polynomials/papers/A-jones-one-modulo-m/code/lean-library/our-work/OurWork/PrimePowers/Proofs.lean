-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Proofs of the statements in `Statements.lean`.
-/
import OurWork.Certificates.ProofsModuli

open LaurentPolynomial Diagram

namespace OurWork

/-- The value of the Jones polynomial of a knot at `t = 1` is 1. -/
theorem eval_one_jonesPolynomial (J : Knot3) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 J.jonesPolynomial = 1 := by
  obtain ⟨P, o, h⟩ := PD.exists_isDiagramOf_link J
  rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones _ _ _ h]
  simpa using (LinkPoly.eval_jones_one_and_cubeRoot_proved (le_refl 1) J P o h).1

/-- Proof of `OurWork.jonesPolynomial_pow_eq_one`. -/
theorem jonesPolynomial_pow_eq_one_proved (J : Knot3) (n : ℕ) (hn : n ≠ 0)
    (h : J.jonesPolynomial ^ n = 1) :
    J.jonesPolynomial = 1 := by
  have h1 := eval_one_jonesPolynomial J
  have hmul : (∑ i ∈ Finset.range n, J.jonesPolynomial ^ i) * (J.jonesPolynomial - 1) = 0 := by
    rw [geom_sum_mul, h, sub_self]
  rcases mul_eq_zero.mp hmul with h0 | h0
  · have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1) h0
    rw [map_sum, map_zero] at h2
    simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Nat.cast_eq_zero] at h2
    exact absurd h2 hn
  · exact sub_eq_zero.mp h0

/-- Proof of `OurWork.exists_jones_one_mod_mul`. -/
theorem exists_jones_one_mod_mul_proved (m p : ℕ) (hp : p ∣ m)
    (h : ∃ J : Knot3, (∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1) :
    ∃ J : Knot3, (∀ j : ℤ, ((m * p : ℕ) : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  obtain ⟨J, hJ, hne⟩ := h
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain rfl := Nat.eq_zero_of_zero_dvd hp
    obtain ⟨g, hg⟩ := (dvd_coeff_iff _ _).mp hJ
    apply hne
    rw [← sub_eq_zero, hg]
    simp
  have hJ' : ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * 0)).coeff j := by
    rw [mul_zero, T_zero]
    exact hJ
  obtain ⟨⟨S, hS⟩, hall⟩ := jones_iteratedConnectedSum_proved J m p hp 0 hJ'
  refine ⟨S, ?_, fun h1 => hne ?_⟩
  · have h2 := hall S hS
    rw [zero_mul, mul_zero, T_zero] at h2
    exact h2
  · rw [jonesPolynomial_of_isIteratedConnectedSum J p S hS] at h1
    exact jonesPolynomial_pow_eq_one_proved J p hp0 h1

/-- Proof of `OurWork.exists_jones_one_mod_pow`. -/
theorem exists_jones_one_mod_pow_proved (m : ℕ)
    (h : ∃ J : Knot3, (∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ J : Knot3, (∀ j : ℤ, ((m ^ n : ℕ) : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n hn ih =>
    rw [pow_succ]
    exact exists_jones_one_mod_mul_proved (m ^ n) m (dvd_pow_self m (by omega)) ih

/-- Proof of `OurWork.exists_jones_one_mod_prime_pow`. -/
theorem exists_jones_one_mod_prime_pow_proved (p : ℕ) (hp : p ∈ ({2, 3, 5} : Finset ℕ)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ J : Knot3, (∀ j : ℤ, ((p ^ k : ℕ) : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  refine exists_jones_one_mod_pow_proved p (exists_jones_one_mod_proved p ?_) k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  omega

end OurWork
