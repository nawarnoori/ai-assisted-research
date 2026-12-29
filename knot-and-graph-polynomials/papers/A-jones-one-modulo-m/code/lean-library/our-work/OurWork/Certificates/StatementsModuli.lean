-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Knots whose Jones polynomial is 1 modulo m, for m = 2, 3, 4, 5: statements.  The proofs are in
`ProofsModuli.lean`.
-/
import OurWork.Consequences.Statements
import OurWork.Certificates.Knot12nh229
import OurWork.Certificates.Growth.Knot15nh015386
import OurWork.Certificates.Knot16nh0186985

/-!
# Knots with `V = 1` modulo `m` and `V ≠ 1`, for `m = 2, 3, 4, 5`

The codes are those that Regina gives for the census knots 12nh_229, 15nh_015386 and 16nh_0186985.
Lean proves that each is a diagram of a knot; that these knots are the census knots with those
names is not a statement in Lean.
-/

open LaurentPolynomial Diagram

namespace OurWork

/-- There is a knot in `ℝ³` with the diagram code of 12nh_229; for each such knot and each
direction, every coefficient of `V - 1` is divisible by 2, and `V` is not 1. -/
theorem knot12nh229_mod_two :
    (∃ (J : Knot3) (o : Certificates.Knot12nh229.code.Orientation), Certificates.Knot12nh229.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot12nh229.code.Orientation), Certificates.Knot12nh229.code.IsDiagramOf o J →
      (∀ j : ℤ, (2 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- There is a knot in `ℝ³` with the diagram code of 15nh_015386; for each such knot and each
direction, every coefficient of `V - 1` is divisible by 4, and `V` is not 1. -/
theorem knot15nh015386_mod_four :
    (∃ (J : Knot3) (o : Certificates.Knot15nh015386.code.Orientation), Certificates.Knot15nh015386.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot15nh015386.code.Orientation), Certificates.Knot15nh015386.code.IsDiagramOf o J →
      (∀ j : ℤ, (4 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- There is a knot in `ℝ³` with the diagram code of 16nh_0186985; for each such knot and each
direction, every coefficient of `V - 1` is divisible by 4, and `V` is not 1. -/
theorem knot16nh0186985_mod_four :
    (∃ (J : Knot3) (o : Certificates.Knot16nh0186985.code.Orientation), Certificates.Knot16nh0186985.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot16nh0186985.code.Orientation), Certificates.Knot16nh0186985.code.IsDiagramOf o J →
      (∀ j : ℤ, (4 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- Some knot has a Jones polynomial that is 1 modulo 2 and is not 1. -/
theorem exists_jones_one_mod_two :
    ∃ J : Knot3, (∀ j : ℤ, (2 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- Some knot has a Jones polynomial that is 1 modulo 3 and is not 1. -/
theorem exists_jones_one_mod_three :
    ∃ J : Knot3, (∀ j : ℤ, (3 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- Some knot has a Jones polynomial that is 1 modulo 4 and is not 1. -/
theorem exists_jones_one_mod_four :
    ∃ J : Knot3, (∀ j : ℤ, (4 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- For each `m` in `{2, 3, 4, 5}` some knot has a Jones polynomial that is 1 modulo `m` and is
not 1. -/
theorem exists_jones_one_mod (m : ℕ) (hm : m ∈ ({2, 3, 4, 5} : Finset ℕ)) :
    ∃ J : Knot3, (∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

end OurWork
