-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Knots whose Jones polynomial is a single power of t modulo m: statements.
-/
import Canon.LinkPoly.Jones
import Canon.Diagram.Presents

/-!
# Jones polynomials that are a single power of `t` modulo `m`: statements

In the library the Jones polynomial `LinkPoly.jones P o` of an oriented diagram is a Laurent
polynomial in `T = t ^ (1 / 2)`, so the power `t ^ k` is `T (2 * k)`, and the value at `t = i` is
the value at `T = exp (π i / 4)`.  These are Result 16 of `results-draft.md`, its side statement
on the value at `i`, and the consequence for whole-number coefficients.
-/

open scoped Manifold
open LaurentPolynomial

namespace OurWork

/-- Result 16.  Let `K` be a knot in the 3-sphere, `(P, o)` an oriented diagram of `K`, `m ≥ 2`
and `k` an integer.  If `m` divides every coefficient of `V - t ^ k`, then `6 m` divides `k`. -/
theorem six_mul_dvd_of_jones_single_power
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j) :
    6 * (m : ℤ) ∣ k :=
  sorry

/-- Side statement of Result 16: under the same hypothesis the value of `V` at `t = i` is `1` if
`m` is even, and `(-1) ^ (k / (6 m))` if `m` is odd. -/
theorem eval_I_of_jones_single_power
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j) :
    (Even m → eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
        (LinkPoly.jones P o) = 1) ∧
      (Odd m → eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
        (LinkPoly.jones P o) = (-1 : ℂ) ^ (k / (6 * (m : ℤ)))) :=
  sorry

/-- If the Jones polynomial of a knot is exactly `t ^ k`, then `k = 0`.

First proved or stated (we believe): Ganzell (2014), Local moves and restrictions on the Jones
polynomial. -/
theorem eq_zero_of_jones_eq_power
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (k : ℤ) (hV : LinkPoly.jones P o = T (2 * k)) : k = 0 :=
  sorry

end OurWork
