-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The 18-crossing knot whose Jones polynomial is `t ^ 18` modulo 3: statements.  The proofs are in
`Proofs18.lean`.
-/
import OurWork.Consequences.Statements
import OurWork.Certificates.Knot18nh00594480

/-!
# A knot with `V = t ^ 18` modulo 3

`Knot18nh00594480.code` is a planar diagram code with 18 crossings that Regina gives for the
census knot 18nh_00594480.  Lean proves that it is a diagram of a knot; that this knot is the
census knot with that name is not a statement in Lean.  The library writes `T 1` for
`t ^ (1/2)`, so `t ^ 18` is `T (2 * 18)`.
-/

open scoped Manifold
open LaurentPolynomial Diagram

namespace OurWork

/-- There is a knot in the 3-sphere with this diagram code; for each such knot and each direction,
every coefficient of `V - t ^ 18` is divisible by 3.  Here `V` is computed from the diagram. -/
theorem knot18nh00594480_mod_three :
    (∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOfSphere o K) ∧
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOfSphere o K →
        ∀ j : ℤ, (3 : ℤ) ∣ (LinkPoly.jones Certificates.Knot18nh00594480.code o - T (2 * 18)).coeff j := by
  sorry

/-- The same for knots in `ℝ³`, where the library defines `V` for the knot itself. -/
theorem knot18nh00594480_mod_three_space :
    (∃ (J : Knot3) (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOf o J) ∧
    ∀ (J : Knot3) (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOf o J →
      ∀ j : ℤ, (3 : ℤ) ∣ (J.jonesPolynomial - T (2 * 18)).coeff j := by
  sorry

/-- The bound of Result 16 (if `V` is `t ^ k` modulo `m` then `6 m` divides `k`) is attained for
`m = 3`: some knot in the 3-sphere has `V = t ^ (6 * 3)` modulo 3. -/
theorem six_mul_attained_three :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      ∀ j : ℤ, ((3 : ℕ) : ℤ) ∣ (LinkPoly.jones P o - T (2 * (6 * 3))).coeff j := by
  sorry

/-- Each knot in `ℝ³` with this diagram code has a connected sum with its mirror image, and every
such sum has `V = 1` modulo 3. -/
theorem knot18nh00594480_mirror_sum :
    ∀ (J : Knot3) (o : Certificates.Knot18nh00594480.code.Orientation), Certificates.Knot18nh00594480.code.IsDiagramOf o J →
      (∃ S : Knot3, Knot.IsConnectedSum J J.mirror S) ∧
        ∀ S : Knot3, Knot.IsConnectedSum J J.mirror S →
          ∀ j : ℤ, (3 : ℤ) ∣ (S.jonesPolynomial - 1).coeff j := by
  sorry

end OurWork
