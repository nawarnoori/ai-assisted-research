-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Knots whose Jones polynomial is a single power of t modulo a power of 2 or 3: statements.  The
proofs are in `Proofs.lean`.
-/
import OurWork.Consequences.Statements

/-!
# The bound of Result 16 for the powers of 2 and of 3

Result 16 says that if `V` is `t ^ k` modulo `m` then `6 m` divides `k`.  Here the exponent `6 m`
is reached when `m` is a power of 2 or of 3.  The library writes `T 1` for `t ^ (1/2)`, so `t ^ k`
is `T (2 * k)`.
-/

open scoped Manifold
open LaurentPolynomial Diagram

namespace OurWork

/-- If some knot has `V = t ^ k` modulo `m`, and `p` divides `m`, then some knot has
`V = t ^ (k p)` modulo `m p`: the connected sum of `p` copies.  The divisor `p` need not be prime. -/
theorem exists_jones_T_mod_mul (m p : ℕ) (hp : p ∣ m) (k : ℤ)
    (h : ∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) :
    ∃ J : Knot3, ∀ j : ℤ, ((m * p : ℕ) : ℤ) ∣ (J.jonesPolynomial - T (2 * (k * p))).coeff j := by
  sorry

/-- For each `a ≥ 1` some knot has `V = t ^ (6 * 2 ^ a)` modulo `2 ^ a`. -/
theorem exists_jones_T_two_pow (a : ℕ) (ha : 1 ≤ a) :
    ∃ J : Knot3, ∀ j : ℤ, ((2 ^ a : ℕ) : ℤ) ∣ (J.jonesPolynomial - T (2 * (6 * ((2 ^ a : ℕ) : ℤ)))).coeff j := by
  sorry

/-- For each `a ≥ 1` some knot has `V = t ^ (6 * 3 ^ a)` modulo `3 ^ a`. -/
theorem exists_jones_T_three_pow (a : ℕ) (ha : 1 ≤ a) :
    ∃ J : Knot3, ∀ j : ℤ, ((3 ^ a : ℕ) : ℤ) ∣ (J.jonesPolynomial - T (2 * (6 * ((3 ^ a : ℕ) : ℤ)))).coeff j := by
  sorry

/-- The bound of Result 16 is attained for `m = 2 ^ a`, for knots in the 3-sphere and `V` computed
from a diagram, as in `six_mul_attained_two`. -/
theorem six_mul_attained_two_pow (a : ℕ) (ha : 1 ≤ a) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((2 ^ a : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * ((2 ^ a : ℕ) : ℤ)))).coeff j := by
  sorry

/-- The bound of Result 16 is attained for `m = 3 ^ a`, for knots in the 3-sphere and `V` computed
from a diagram, as in `six_mul_attained_three`. -/
theorem six_mul_attained_three_pow (a : ℕ) (ha : 1 ≤ a) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((3 ^ a : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * ((3 ^ a : ℕ) : ℤ)))).coeff j := by
  sorry

/-- Let `m` be a power of 2 or of 3, and `m ≠ 1`.  Some knot has `V = t ^ k` modulo `m` exactly when
`6 m` divides `k`. -/
theorem exists_jones_T_mod_iff (m a : ℕ) (ha : 1 ≤ a) (hm : m = 2 ^ a ∨ m = 3 ^ a) (k : ℤ) :
    (∃ J : Knot3, ∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) ↔
      6 * (m : ℤ) ∣ k := by
  sorry

end OurWork
