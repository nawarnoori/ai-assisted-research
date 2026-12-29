-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Statements about concrete knots, given by planar diagram codes.  The proofs are in `Proofs.lean`.
-/
import OurWork.Consequences.Statements
import OurWork.ResidueClasses.Statements
import OurWork.Certificates.Knot12n237
import OurWork.Certificates.Knot12nh509

/-!
# Concrete knots whose Jones polynomial is a single power of `t` modulo 2 or 3

`Knot12n237.code` and `Knot12nh509.code` are planar diagram codes with 12 crossings, taken from
KnotInfo (12n_237) and from Regina for the census knot 12nh_509.  Lean proves that each code is a
diagram of a knot.  That these knots are the table entries with those names is not a statement in
Lean.  The library writes `T 1` for `t ^ (1/2)`, so `t ^ 12` is `T 24`.
-/

open scoped Manifold
open LaurentPolynomial Diagram

namespace OurWork

/-- There is a knot in `ℝ³` with the diagram code of 12n237; for each such knot and each direction,
every coefficient of `V - t ^ 12` is even. -/
theorem knot12n237_mod_two :
    (∃ (J : Knot3) (o : Certificates.Knot12n237.code.Orientation),
      Certificates.Knot12n237.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot12n237.code.Orientation),
      Certificates.Knot12n237.code.IsDiagramOf o J →
        ∀ j : ℤ, (2 : ℤ) ∣ (J.jonesPolynomial - T 24).coeff j := by
  sorry

/-- The bound of Result 16 (if `V` is `t ^ k` modulo `m` then `6 m` divides `k`) is attained for
`m = 2`: some knot in the 3-sphere has `V = t ^ (6 * 2)` modulo 2. -/
theorem six_mul_attained_two :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((2 : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * 2))).coeff j := by
  sorry

/-- The number of Jones polynomials modulo 2 in a window does not change when the window moves
by 12 (Result 9 with the knot 12n237 supplied). -/
theorem card_jonesWindow_two_add_twelve (a : ℤ) (w : ℕ) :
    Nat.card (jonesWindow 2 (a + 12) w) = Nat.card (jonesWindow 2 a w) := by
  sorry

/-- There is a knot in `ℝ³` with the diagram code of 12nh_509; for each such knot and each
direction, every coefficient of `V - 1` is divisible by 3, and `V` is not 1. -/
theorem knot12nh509_mod_three :
    (∃ (J : Knot3) (o : Certificates.Knot12nh509.code.Orientation),
      Certificates.Knot12nh509.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot12nh509.code.Orientation),
      Certificates.Knot12nh509.code.IsDiagramOf o J →
        (∀ j : ℤ, (3 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

end OurWork
