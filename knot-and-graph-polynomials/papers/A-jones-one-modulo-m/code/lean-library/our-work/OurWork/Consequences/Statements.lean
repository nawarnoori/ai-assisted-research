-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Consequences of Result 16 for connected sums, crossing numbers and determinants: statements.
-/
import OurWork.SinglePower.SixthRootStatements
import Canon.Knot.JonesPolynomial
import Canon.Knot.ConnectedSum
import Canon.Knot.CrossingNumber
import Canon.Knot.Standard

/-!
# Consequences of the theorem on single powers of `t` modulo `m`: statements

The library's Jones polynomial is a Laurent polynomial in `T = t ^ (1 / 2)`, so `t ^ k` is
`T (2 * k)`.  Connected sums, mirror images and the crossing number are defined in the library for
knots in `ℝ³`, so those statements are about knots in `ℝ³`; the others are about knots in the
3-sphere.
-/

open scoped Manifold
open LaurentPolynomial

universe u

namespace OurWork

/-- Knots in `ℝ³`, as the library writes them: links with one component. -/
abbrev Knot3 := Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1

/-- If the Jones polynomial of `L` is `t ^ k` modulo `m`, then the connected sum of `L` with its
mirror image exists and has Jones polynomial `1` modulo `m`. -/
theorem jones_connectedSum_mirror (L : Knot3) (m : ℕ) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (L.jonesPolynomial - T (2 * k)).coeff j) :
    (∃ S : Knot3, Knot.IsConnectedSum L L.mirror S) ∧
      ∀ S : Knot3, Knot.IsConnectedSum L L.mirror S →
        ∀ j : ℤ, (m : ℤ) ∣ (S.jonesPolynomial - 1).coeff j :=
  sorry

/-- If the Jones polynomial of `L` is `t ^ k` modulo `m` and `p` divides `m`, then the connected
sum of `p` copies of `L` exists and has Jones polynomial `t ^ (k p)` modulo `m p`. -/
theorem jones_iteratedConnectedSum (L : Knot3) (m p : ℕ) (hp : p ∣ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (L.jonesPolynomial - T (2 * k)).coeff j) :
    (∃ S : Knot3, Knot.IsIteratedConnectedSum (List.replicate p L) S) ∧
      ∀ S : Knot3, Knot.IsIteratedConnectedSum (List.replicate p L) S →
        ∀ j : ℤ, ((m * p : ℕ) : ℤ) ∣ (S.jonesPolynomial - T (2 * (k * p))).coeff j :=
  sorry

/-- In the Jones polynomial of a diagram of a knot with `n` crossings, only powers `t ^ (j / 2)`
with `|j| ≤ 3 n` occur. -/
theorem natAbs_le_of_coeff_jones_ne_zero (P : Diagram.PD) (o : P.Orientation)
    (h : P.numComponentsB = 1) (j : ℤ) (hj : (LinkPoly.jones P o).coeff j ≠ 0) :
    j.natAbs ≤ 3 * P.numCrossings :=
  sorry

/-- If the Jones polynomial of a knot is `t ^ k` modulo `m` with `m ≥ 2` and `k ≠ 0`, then every
diagram of the knot has at least `4 m` crossings. -/
theorem four_mul_le_numCrossings
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (hk : k ≠ 0)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j) :
    4 * m ≤ P.numCrossings :=
  sorry

/-- The same bound for the crossing number of a knot in `ℝ³`. -/
theorem four_mul_le_crossingNumber (L : Knot3) (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (hk : k ≠ 0)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (L.jonesPolynomial - T (2 * k)).coeff j) :
    4 * m ≤ Knot.crossingNumber L :=
  sorry

/-- If the Jones polynomial of a knot is `t ^ k` modulo `m`, then the determinant of
the knot is `1` or `-1` modulo `m`.  The determinant is the order of the torsion of the first
homology of any double covering of the sphere branched along the knot. -/
theorem determinant_of_jones_single_power
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j)
    (M : Type u) [TopologicalSpace M] (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (m : ℤ) ∣ (orderTorsionH1 M : ℤ) - s :=
  sorry

/-- Under the same hypothesis, if `3` divides `m` then `3` does not divide the determinant. -/
theorem not_three_dvd_determinant
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (h3 : 3 ∣ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j)
    (M : Type u) [TopologicalSpace M] (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    ¬ 3 ∣ orderTorsionH1 M :=
  sorry

/-- Point 4 of Theorem 6.5, the arithmetic part: the least `j ≥ 1` for which `3 ^ j` is `1` or
`-1` modulo `2 m` is `1, 2, 2, 3, 4, 4` for `m = 2, 4, 5, 7, 8, 10`. -/
theorem isLeast_three_pow :
    ∀ c ∈ ([(2, 1), (4, 2), (5, 2), (7, 3), (8, 4), (10, 4)] : List (ℕ × ℕ)),
      IsLeast {j : ℕ | 1 ≤ j ∧
        (2 * (c.1 : ℤ) ∣ 3 ^ j - 1 ∨ 2 * (c.1 : ℤ) ∣ 3 ^ j + 1)} c.2 :=
  sorry

/-- Point 4 of Theorem 6.5 for knots: if `V` is `1` modulo `m`, the dimension `d` of the first
homology of the double branched covering with coefficients in `ℤ/3` is `0`, or at least
`2, 4, 4, 6, 8, 8` for `m = 2, 4, 5, 7, 8, 10`. -/
theorem dimH1Mod3_eq_zero_or_le
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (c : ℕ × ℕ) (hc : c ∈ [(2, 1), (4, 2), (5, 2), (7, 3), (8, 4), (10, 4)])
    (hV : ∀ j : ℤ, (c.1 : ℤ) ∣ (LinkPoly.jones P o - 1).coeff j)
    (M : Type u) [TopologicalSpace M] (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    dimH1Mod3 M = 0 ∨ 2 * c.2 ≤ dimH1Mod3 M :=
  sorry

end OurWork
