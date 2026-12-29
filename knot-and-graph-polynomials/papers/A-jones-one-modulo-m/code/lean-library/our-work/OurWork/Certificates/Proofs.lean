-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Proofs of the statements in `Statements.lean`.
-/
import OurWork.ResidueClasses.Two
import OurWork.Certificates.Knot12n237
import OurWork.Certificates.Knot12nh509

open scoped Manifold
open LaurentPolynomial Diagram

namespace OurWork

open Knot.Link.JonesPolynomialSanity (jonesPolynomial_eq_jones)

namespace Certificates

theorem Knot12n237.dvd (o : Knot12n237.code.Orientation) :
    ((2 : ℤ) : ℤ[T;T⁻¹]) ∣ LinkPoly.jones Knot12n237.code o - T 24 :=
  ⟨T 4 - 2 * T 6 + 4 * T 8 - 5 * T 10 + 6 * T 12 - 6 * T 14 + 5 * T 16 - 4 * T 18 + 2 * T 20 - T 22,
    by rw [Knot12n237.jones_eq]; push_cast; ring⟩

theorem Knot12nh509.dvd (o : Knot12nh509.code.Orientation) :
    ((3 : ℤ) : ℤ[T;T⁻¹]) ∣ LinkPoly.jones Knot12nh509.code o - 1 :=
  ⟨-T 2 + 2 * T 4 - 3 * T 6 + 4 * T 8 - 4 * T 10 + 4 * T 12 - 3 * T 14 + 2 * T 16 - T 18,
    by rw [Knot12nh509.jones_eq, T_zero]; push_cast; ring⟩

/-- `V` is not 1, because its value at `t ^ (1/2) = 2` is not 1. -/
theorem Knot12nh509.ne_one (o : Knot12nh509.code.Orientation) :
    LinkPoly.jones Knot12nh509.code o ≠ 1 := by
  intro h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rw [Knot12nh509.jones_eq] at h2
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one, LaurentPolynomial.eval₂_T] at h2
  norm_num at h2

end Certificates

/-- Proof of `OurWork.knot12n237_mod_two`. -/
theorem knot12n237_mod_two_proved :
    (∃ (J : Knot3) (o : Certificates.Knot12n237.code.Orientation),
      Certificates.Knot12n237.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot12n237.code.Orientation),
      Certificates.Knot12n237.code.IsDiagramOf o J →
        ∀ j : ℤ, (2 : ℤ) ∣ (J.jonesPolynomial - T 24).coeff j := by
  constructor
  · obtain ⟨o⟩ := Certificates.Knot12n237.code.nonempty_orientation
    obtain ⟨J, hJ, -⟩ :=
      Certificates.exists_knot_of_code _ Certificates.Knot12n237.numComponents_eq o
    exact ⟨J, o, hJ⟩
  · intro J o h
    rw [jonesPolynomial_eq_jones J _ o h, dvd_coeff_iff]
    exact Certificates.Knot12n237.dvd o

/-- Proof of `OurWork.six_mul_attained_two`. -/
theorem six_mul_attained_two_proved :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((2 : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * 2))).coeff j := by
  obtain ⟨o⟩ := Certificates.Knot12n237.code.nonempty_orientation
  obtain ⟨J, -, hJ⟩ :=
    Certificates.exists_knot_of_code _ Certificates.Knot12n237.numComponents_eq o
  exact ⟨_, _, o, hJ, (dvd_coeff_iff _ _).mpr (Certificates.Knot12n237.dvd o)⟩

/-- Proof of `OurWork.card_jonesWindow_two_add_twelve`. -/
theorem card_jonesWindow_two_add_twelve_proved (a : ℤ) (w : ℕ) :
    Nat.card (jonesWindow 2 (a + 12) w) = Nat.card (jonesWindow 2 a w) := by
  obtain ⟨⟨J, o, hJ⟩, h⟩ := knot12n237_mod_two_proved
  exact card_jonesWindow_shift_proved 2 J 12 (h J o hJ) a w

/-- Proof of `OurWork.knot12nh509_mod_three`. -/
theorem knot12nh509_mod_three_proved :
    (∃ (J : Knot3) (o : Certificates.Knot12nh509.code.Orientation),
      Certificates.Knot12nh509.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot12nh509.code.Orientation),
      Certificates.Knot12nh509.code.IsDiagramOf o J →
        (∀ j : ℤ, (3 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  constructor
  · obtain ⟨o⟩ := Certificates.Knot12nh509.code.nonempty_orientation
    obtain ⟨J, hJ, -⟩ :=
      Certificates.exists_knot_of_code _ Certificates.Knot12nh509.numComponents_eq o
    exact ⟨J, o, hJ⟩
  · intro J o h
    rw [jonesPolynomial_eq_jones J _ o h, dvd_coeff_iff]
    exact ⟨Certificates.Knot12nh509.dvd o, Certificates.Knot12nh509.ne_one o⟩

end OurWork
