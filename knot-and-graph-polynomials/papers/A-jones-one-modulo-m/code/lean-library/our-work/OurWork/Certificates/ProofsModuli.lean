-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Proofs of the statements in `StatementsModuli.lean`.
-/
import OurWork.ResidueClasses.Two
import OurWork.Certificates.Proofs
import OurWork.Certificates.Proofs17
import OurWork.Certificates.Knot12nh229
import OurWork.Certificates.Growth.Knot15nh015386
import OurWork.Certificates.Knot16nh0186985

open LaurentPolynomial Diagram

namespace OurWork

open Knot.Link.JonesPolynomialSanity (jonesPolynomial_eq_jones)

namespace Certificates

/-- From the polynomial of a code with one component to the knots with this code. -/
theorem mod_and_ne_one {P : PD} {m : ℤ} (h1 : P.numComponentsB = 1)
    (hd : ∀ o : P.Orientation, (m : ℤ[T;T⁻¹]) ∣ LinkPoly.jones P o - 1)
    (hn : ∀ o : P.Orientation, LinkPoly.jones P o ≠ 1) :
    (∃ (J : Knot3) (o : P.Orientation), P.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : P.Orientation), P.IsDiagramOf o J →
      (∀ j : ℤ, m ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  constructor
  · obtain ⟨o⟩ := P.nonempty_orientation
    obtain ⟨J, hJ, -⟩ := exists_knot_of_code P h1 o
    exact ⟨J, o, hJ⟩
  · intro J o h
    rw [jonesPolynomial_eq_jones J _ o h, dvd_coeff_iff]
    exact ⟨hd o, hn o⟩

/-- A Laurent polynomial whose value at `t ^ (1/2) = 2` is not 1 is not 1. -/
theorem ne_one_of_eval {f : ℤ[T;T⁻¹]} (h : LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero) f ≠ 1) : f ≠ 1 := by
  rintro rfl
  exact h (map_one _)

theorem Knot12nh229.dvd (o : Knot12nh229.code.Orientation) :
    ((2 : ℤ) : ℤ[T;T⁻¹]) ∣ LinkPoly.jones Knot12nh229.code o - 1 :=
  ⟨-T 2 + 2 * T 4 - 3 * T 6 + 4 * T 8 - 4 * T 10 + 4 * T 12 - 3 * T 14 + 2 * T 16 - T 18,
    by rw [Knot12nh229.jones_eq, T_zero]; push_cast; ring⟩

theorem Knot12nh229.ne_one (o : Knot12nh229.code.Orientation) :
    LinkPoly.jones Knot12nh229.code o ≠ 1 := by
  apply ne_one_of_eval
  rw [Knot12nh229.jones_eq]
  simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, LaurentPolynomial.eval₂_T]
  norm_num

theorem Knot15nh015386.dvd (o : Knot15nh015386.code.Orientation) :
    ((4 : ℤ) : ℤ[T;T⁻¹]) ∣ LinkPoly.jones Knot15nh015386.code o - 1 :=
  ⟨-T (-18) + 2 * T (-16) - 3 * T (-14) + 4 * T (-12) - 4 * T (-10) + 4 * T (-8) - 3 * T (-6) + 2 * T (-4) - T (-2),
    by rw [Knot15nh015386.jones_eq, T_zero]; push_cast; ring⟩

theorem Knot15nh015386.ne_one (o : Knot15nh015386.code.Orientation) :
    LinkPoly.jones Knot15nh015386.code o ≠ 1 := by
  apply ne_one_of_eval
  rw [Knot15nh015386.jones_eq]
  simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, LaurentPolynomial.eval₂_T]
  norm_num

theorem Knot16nh0186985.dvd (o : Knot16nh0186985.code.Orientation) :
    ((4 : ℤ) : ℤ[T;T⁻¹]) ∣ LinkPoly.jones Knot16nh0186985.code o - 1 :=
  ⟨-T 2 + 3 * T 4 - 5 * T 6 + 7 * T 8 - 8 * T 10 + 8 * T 12 - 7 * T 14 + 5 * T 16 - 3 * T 18 + T 20,
    by rw [Knot16nh0186985.jones_eq, T_zero]; push_cast; ring⟩

theorem Knot16nh0186985.ne_one (o : Knot16nh0186985.code.Orientation) :
    LinkPoly.jones Knot16nh0186985.code o ≠ 1 := by
  apply ne_one_of_eval
  rw [Knot16nh0186985.jones_eq]
  simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, LaurentPolynomial.eval₂_T]
  norm_num

end Certificates

/-- Proof of `OurWork.knot12nh229_mod_two`. -/
theorem knot12nh229_mod_two_proved :
    (∃ (J : Knot3) (o : Certificates.Knot12nh229.code.Orientation), Certificates.Knot12nh229.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot12nh229.code.Orientation), Certificates.Knot12nh229.code.IsDiagramOf o J →
      (∀ j : ℤ, (2 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  exact Certificates.mod_and_ne_one Certificates.Knot12nh229.numComponents_eq Certificates.Knot12nh229.dvd
    Certificates.Knot12nh229.ne_one

/-- Proof of `OurWork.knot15nh015386_mod_four`. -/
theorem knot15nh015386_mod_four_proved :
    (∃ (J : Knot3) (o : Certificates.Knot15nh015386.code.Orientation), Certificates.Knot15nh015386.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot15nh015386.code.Orientation), Certificates.Knot15nh015386.code.IsDiagramOf o J →
      (∀ j : ℤ, (4 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  exact Certificates.mod_and_ne_one Certificates.Knot15nh015386.numComponents_eq Certificates.Knot15nh015386.dvd
    Certificates.Knot15nh015386.ne_one

/-- Proof of `OurWork.knot16nh0186985_mod_four`. -/
theorem knot16nh0186985_mod_four_proved :
    (∃ (J : Knot3) (o : Certificates.Knot16nh0186985.code.Orientation), Certificates.Knot16nh0186985.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot16nh0186985.code.Orientation), Certificates.Knot16nh0186985.code.IsDiagramOf o J →
      (∀ j : ℤ, (4 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  exact Certificates.mod_and_ne_one Certificates.Knot16nh0186985.numComponents_eq Certificates.Knot16nh0186985.dvd
    Certificates.Knot16nh0186985.ne_one

/-- Proof of `OurWork.exists_jones_one_mod_two`. -/
theorem exists_jones_one_mod_two_proved :
    ∃ J : Knot3, (∀ j : ℤ, (2 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  obtain ⟨⟨J, o, hJ⟩, h⟩ := knot12nh229_mod_two_proved
  exact ⟨J, h J o hJ⟩

/-- Proof of `OurWork.exists_jones_one_mod_three`. -/
theorem exists_jones_one_mod_three_proved :
    ∃ J : Knot3, (∀ j : ℤ, (3 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  obtain ⟨⟨J, o, hJ⟩, h⟩ := knot12nh509_mod_three_proved
  exact ⟨J, h J o hJ⟩

/-- Proof of `OurWork.exists_jones_one_mod_four`. -/
theorem exists_jones_one_mod_four_proved :
    ∃ J : Knot3, (∀ j : ℤ, (4 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  obtain ⟨⟨J, o, hJ⟩, h⟩ := knot15nh015386_mod_four_proved
  exact ⟨J, h J o hJ⟩

/-- Proof of `OurWork.exists_jones_one_mod`. -/
theorem exists_jones_one_mod_proved (m : ℕ) (hm : m ∈ ({2, 3, 4, 5} : Finset ℕ)) :
    ∃ J : Knot3, (∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact exists_jones_one_mod_two_proved
  · exact exists_jones_one_mod_three_proved
  · exact exists_jones_one_mod_four_proved
  · exact exists_jones_one_mod_five_proved

end OurWork
