-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Proofs of the statements in `Statements18.lean`.
-/
import OurWork.ResidueClasses.Two
import OurWork.Certificates.Knot18nh00594480

open scoped Manifold
open LaurentPolynomial Diagram

namespace OurWork

open Knot.Link.JonesPolynomialSanity (jonesPolynomial_eq_jones)

theorem Certificates.Knot18nh00594480.dvd (o : Certificates.Knot18nh00594480.code.Orientation) :
    ((3 : ℤ) : ℤ[T;T⁻¹]) ∣ LinkPoly.jones Certificates.Knot18nh00594480.code o - T (2 * 18) :=
  ⟨T 10 - 2 * T 12 + 4 * T 14 - 5 * T 16 + 5 * T 18 - 4 * T 20 + 2 * T 22 - 2 * T 26 + 3 * T 28 -
    3 * T 30 + 2 * T 32 - T 34, by
      rw [Certificates.Knot18nh00594480.jones_eq, show (2 * 18 : ℤ) = 36 by norm_num]; push_cast; ring⟩

/-- Proof of `OurWork.knot18nh00594480_mod_three`. -/
theorem knot18nh00594480_mod_three_proved :
    (∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOfSphere o K) ∧
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOfSphere o K →
        ∀ j : ℤ, (3 : ℤ) ∣ (LinkPoly.jones Certificates.Knot18nh00594480.code o - T (2 * 18)).coeff j := by
  obtain ⟨o⟩ := Certificates.Knot18nh00594480.code.nonempty_orientation
  obtain ⟨J, -, hJ⟩ := Certificates.exists_knot_of_code _ Certificates.Knot18nh00594480.numComponents_eq o
  exact ⟨⟨_, o, hJ⟩, fun _ o _ => (dvd_coeff_iff _ _).mpr (Certificates.Knot18nh00594480.dvd o)⟩

/-- Proof of `OurWork.knot18nh00594480_mod_three_space`. -/
theorem knot18nh00594480_mod_three_space_proved :
    (∃ (J : Knot3) (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOf o J →
      ∀ j : ℤ, (3 : ℤ) ∣ (J.jonesPolynomial - T (2 * 18)).coeff j := by
  constructor
  · obtain ⟨o⟩ := Certificates.Knot18nh00594480.code.nonempty_orientation
    obtain ⟨J, hJ, -⟩ := Certificates.exists_knot_of_code _ Certificates.Knot18nh00594480.numComponents_eq o
    exact ⟨J, o, hJ⟩
  · intro J o h
    rw [jonesPolynomial_eq_jones J _ o h, dvd_coeff_iff]
    exact Certificates.Knot18nh00594480.dvd o

/-- Proof of `OurWork.six_mul_attained_three`. -/
theorem six_mul_attained_three_proved :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((3 : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * 3))).coeff j := by
  obtain ⟨⟨K, o, hK⟩, h⟩ := knot18nh00594480_mod_three_proved
  exact ⟨K, _, o, hK, h K o hK⟩

/-- Proof of `OurWork.knot18nh00594480_mirror_sum`. -/
theorem knot18nh00594480_mirror_sum_proved :
    ∀ (J : Knot3) (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOf o J →
      (∃ S : Knot3, Knot.IsConnectedSum J J.mirror S) ∧
        ∀ S : Knot3, Knot.IsConnectedSum J J.mirror S →
          ∀ j : ℤ, (3 : ℤ) ∣ (S.jonesPolynomial - 1).coeff j := by
  intro J o h
  exact jones_connectedSum_mirror_proved J 3 18 (knot18nh00594480_mod_three_space_proved.2 J o h)

end OurWork
