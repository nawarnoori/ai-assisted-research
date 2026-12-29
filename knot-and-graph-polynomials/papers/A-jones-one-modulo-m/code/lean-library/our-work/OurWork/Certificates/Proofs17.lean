-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Proofs of the statements in `Statements17.lean`.
-/
import OurWork.ResidueClasses.Two
import OurWork.Certificates.Knot17nh1956596

open LaurentPolynomial Diagram

namespace OurWork

open Knot.Link.JonesPolynomialSanity (jonesPolynomial_eq_jones)

namespace Certificates

theorem Knot17nh1956596.dvd (o : Knot17nh1956596.code.Orientation) :
    ((5 : ℤ) : ℤ[T;T⁻¹]) ∣ LinkPoly.jones Knot17nh1956596.code o - 1 :=
  ⟨-T 2 + 3 * T 4 - 6 * T 6 + 9 * T 8 - 11 * T 10 + 12 * T 12 - 11 * T 14 + 9 * T 16 - 6 * T 18 +
    3 * T 20 - T 22, by rw [Knot17nh1956596.jones_eq, T_zero]; push_cast; ring⟩

/-- `V` is not 1, because its value at `t ^ (1/2) = 2` is not 1. -/
theorem Knot17nh1956596.ne_one (o : Knot17nh1956596.code.Orientation) :
    LinkPoly.jones Knot17nh1956596.code o ≠ 1 := by
  intro h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rw [Knot17nh1956596.jones_eq] at h2
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one, LaurentPolynomial.eval₂_T] at h2
  norm_num at h2

end Certificates

/-- Proof of `OurWork.knot17nh1956596_mod_five`. -/
theorem knot17nh1956596_mod_five_proved :
    (∃ (J : Knot3) (o : Certificates.Knot17nh1956596.code.Orientation), Certificates.Knot17nh1956596.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot17nh1956596.code.Orientation), Certificates.Knot17nh1956596.code.IsDiagramOf o J →
      (∀ j : ℤ, (5 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  constructor
  · obtain ⟨o⟩ := Certificates.Knot17nh1956596.code.nonempty_orientation
    obtain ⟨J, hJ, -⟩ := Certificates.exists_knot_of_code _ Certificates.Knot17nh1956596.numComponents_eq o
    exact ⟨J, o, hJ⟩
  · intro J o h
    rw [jonesPolynomial_eq_jones J _ o h, dvd_coeff_iff]
    exact ⟨Certificates.Knot17nh1956596.dvd o, Certificates.Knot17nh1956596.ne_one o⟩

/-- Proof of `OurWork.exists_jones_one_mod_five`. -/
theorem exists_jones_one_mod_five_proved :
    ∃ J : Knot3, (∀ j : ℤ, (5 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  obtain ⟨⟨J, o, hJ⟩, h⟩ := knot17nh1956596_mod_five_proved
  exact ⟨J, h J o hJ⟩

end OurWork
