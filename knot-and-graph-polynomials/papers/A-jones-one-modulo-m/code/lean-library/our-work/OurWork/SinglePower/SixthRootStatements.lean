-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The value of the Jones polynomial at a sixth root of unity for knots with V = 1 modulo m:
statement.
-/
import Canon.LinkPoly.JonesBranchedCover.Statements

/-!
# The sixth root of unity and the sharper factor: statement

Result 11 of `results-draft.md` (Theorem 6.5, points 1 to 3, of `proof-draft-gluing.md`).  The
library's variable is `T = t ^ (1 / 2)`, so the value at `t = exp (π i / 3)` is the value at
`T = exp (π i / 6)`.
-/

open scoped Manifold
open LaurentPolynomial

universe u

namespace OurWork

/-- The dimension over `ℤ/3` of the first singular homology group of `M` with coefficients in
`ℤ/3`, written exactly as in the library's `LinkPoly.eval_jones_sixthRoot`. -/
noncomputable abbrev dimH1Mod3 (M : Type u) [TopologicalSpace M] : ℕ :=
  Module.finrank (ZMod 3) (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{u} (ZMod 3)) 1).obj (ModuleCat.of (ZMod 3) (ULift.{u} (ZMod 3)))).obj
      (TopCat.of M))

/-- The order of the torsion subgroup of the first singular homology group of `M` with integer
coefficients, written exactly as in the library's `LinkPoly.eval_jones_neg_one_of_knot`.  For the
double branched cover of a knot it is the determinant of the knot. -/
noncomputable abbrev orderTorsionH1 (M : Type u) [TopologicalSpace M] : ℕ :=
  Nat.card (AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))

/-- Result 11.  Let `K` be a knot in the 3-sphere whose Jones polynomial `V` is `1` modulo `m`,
with `m ≥ 2`.  The sphere has a double covering branched along `K`, and for every such covering
`M → S³`, with `d` the dimension of the first homology of `M` with coefficients in `ℤ/3`:
* `d = 2 j` is even, and `V(exp (π i / 3)) = ε 3 ^ j` with a sign `ε`, a number that is `1`
  modulo `2 m`;
* if `3` divides `m` then `d = 0`;
* if `d = 0` then `V = 1 + m (1 - t) (1 - t ^ 3) (1 + t ^ 2) (1 - t + t ^ 2) U(t)` with `U` an
  integer Laurent polynomial, and the determinant of `K` is `1` or `-1` modulo `24 m`. -/
theorem jones_sixthRoot_of_modEq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (hV : ∀ k : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - 1).coeff k) :
    (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        (∃ (ε : ℤ) (j : ℕ), (ε = 1 ∨ ε = -1) ∧ dimH1Mod3 M = 2 * j ∧
          eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _))
            (LinkPoly.jones P o) = ((ε * 3 ^ j : ℤ) : ℂ) ∧
          2 * (m : ℤ) ∣ ε * 3 ^ j - 1) ∧
        (3 ∣ m → dimH1Mod3 M = 0) ∧
        (dimH1Mod3 M = 0 →
          (∃ U : ℤ[T;T⁻¹], (∀ k : ℤ, Odd k → U.coeff k = 0) ∧
            LinkPoly.jones P o = 1 + (m : ℤ[T;T⁻¹]) *
              ((1 - T 2) * (1 - T 6) * (1 + T 4) * (1 - T 2 + T 4)) * U) ∧
          ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 24 * (m : ℤ) ∣ (orderTorsionH1 M : ℤ) - s) :=
  sorry

end OurWork
