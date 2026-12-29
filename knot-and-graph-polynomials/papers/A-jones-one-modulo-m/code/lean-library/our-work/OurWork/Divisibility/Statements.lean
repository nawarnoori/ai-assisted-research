-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The divisibility theorem for knots whose Jones polynomial is 1 modulo m: statements.
-/
import Canon.LinkPoly.Jones
import Canon.Diagram.Presents

/-!
# Knots whose Jones polynomial is `1` modulo `m`: statements

In the library the Jones polynomial `LinkPoly.jones P o` of an oriented diagram `(P, o)` is an
integer Laurent polynomial in the variable `T = t ^ (1 / 2)`.  For a knot only even powers of
`T` occur, so `T 2 = t`, `T 4 = t ^ 2`, `T 6 = t ^ 3`.

* `OurWork.jones_sub_one_factor_of_knot`: for every knot, `V - 1` is divisible by
  `(1 - t) (1 - t ^ 3)` (Jones 1987, Proposition 12.5).
* `OurWork.jones_sub_one_factor_of_modEq`: if every coefficient of `V - 1` is divisible by
  `m ≥ 2`, then `V = 1 + m (1 - t) (1 - t ^ 3) (1 + t ^ 2) U(t)` with `U` an integer Laurent
  polynomial in `t` (Theorem 6.1 of our draft `proof-draft-gluing.md`, section 6).

Both are stated, like the library's own results on special values, for a knot `K` in the
3-sphere and any oriented diagram `(P, o)` of it.
-/

open scoped Manifold
open LaurentPolynomial

namespace OurWork

/-- For every knot `K` in the 3-sphere and every oriented diagram `(P, o)` of `K`, the Jones
polynomial satisfies `V - 1 = (1 - t) (1 - t ^ 3) W(t)` with `W` an integer Laurent polynomial
in `t`: in the library's variable `T = t ^ (1 / 2)`, `W` has no odd powers of `T`.

First proved or stated (we believe): Jones (1987), Hecke algebra representations of braid
groups and link polynomials, Proposition 12.5. -/
theorem jones_sub_one_factor_of_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    ∃ W : ℤ[T;T⁻¹], (∀ k : ℤ, Odd k → W.coeff k = 0) ∧
      LinkPoly.jones P o = 1 + (1 - T 2) * (1 - T 6) * W :=
  sorry

/-- Theorem 6.1 of our draft.  Let `K` be a knot in the 3-sphere, `(P, o)` an oriented diagram
of `K`, and `m ≥ 2` a whole number that divides every coefficient of `V - 1`, where `V` is the
Jones polynomial.  Then `V = 1 + m (1 - t) (1 - t ^ 3) (1 + t ^ 2) U(t)` with `U` an integer
Laurent polynomial in `t`: in the library's variable `T = t ^ (1 / 2)`, `U` has no odd powers
of `T`.  (The statement does not assume `V ≠ 1`; for `V = 1` it holds with `U = 0`.) -/
theorem jones_sub_one_factor_of_modEq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (hV : ∀ k : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - 1).coeff k) :
    ∃ U : ℤ[T;T⁻¹], (∀ k : ℤ, Odd k → U.coeff k = 0) ∧
      LinkPoly.jones P o = 1 + (m : ℤ[T;T⁻¹]) * ((1 - T 2) * (1 - T 6) * (1 + T 4)) * U :=
  sorry

end OurWork
