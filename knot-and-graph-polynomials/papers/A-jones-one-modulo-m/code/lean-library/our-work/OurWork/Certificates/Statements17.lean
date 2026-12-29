-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The 17-crossing knot whose Jones polynomial is 1 modulo 5: statements.  The proofs are in
`Proofs17.lean`.
-/
import OurWork.Consequences.Statements
import OurWork.Certificates.Knot17nh1956596

/-!
# A knot with `V = 1` modulo 5 and `V ≠ 1`

`Knot17nh1956596.code` is a planar diagram code with 17 crossings that Regina gives for the census
knot 17nh_1956596.  Lean proves that it is a diagram of a knot; that this knot is the census knot
with that name is not a statement in Lean.
-/

open LaurentPolynomial Diagram

namespace OurWork

/-- There is a knot in `ℝ³` with this diagram code; for each such knot and each direction, every
coefficient of `V - 1` is divisible by 5, and `V` is not 1. -/
theorem knot17nh1956596_mod_five :
    (∃ (J : Knot3) (o : Certificates.Knot17nh1956596.code.Orientation), Certificates.Knot17nh1956596.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot17nh1956596.code.Orientation), Certificates.Knot17nh1956596.code.IsDiagramOf o J →
      (∀ j : ℤ, (5 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- Some knot has a Jones polynomial that is 1 modulo 5 and is not 1. -/
theorem exists_jones_one_mod_five :
    ∃ J : Knot3, (∀ j : ℤ, (5 : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

end OurWork
