import Mathlib
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# Weighted graphs, the numbers `N[c,m]`, the Laplacian and the sandpile group

A finite graph with vertex set `V` and edge set `E` is given by a map `ends : E → Sym2 V`, which sends
each edge to the unordered pair of its ends. Parallel edges and loops are allowed. Each edge has a
weight in a commutative ring `R`.
-/

open Finset

namespace TutteSandpile

variable {V E R : Type*}

/-- Two vertices are related if they are joined by a path of edges from the set `A`. -/
def conn (ends : E → Sym2 V) (A : Finset E) : Setoid V :=
  Relation.EqvGen.setoid fun u v => ∃ e ∈ A, ends e = s(u, v)

/-- The number of connected components of the graph with all vertices and the edge set `A`. -/
noncomputable def comps (ends : E → Sym2 V) (A : Finset E) : ℕ :=
  Nat.card (Quotient (conn ends A))

open Classical in
/-- `N[c,m]`: the sum of the weights of all edge sets `A` with corank `c` and nullity `m`. Corank `c`
means that `A` has `c` more components than the whole graph. Nullity `m` means that the number of edges
of `A` plus its number of components is the number of vertices plus `m`. The weight of `A` is the product
of the weights of its edges. -/
noncomputable def N [Fintype V] [Fintype E] [CommRing R] (ends : E → Sym2 V) (w : E → R)
    (c m : ℕ) : R :=
  ∑ A : Finset E with comps ends A = comps ends univ + c ∧
    #A + comps ends A = Fintype.card V + m, ∏ e ∈ A, w e

open Classical in
/-- The Laplacian. A diagonal entry is the sum of the weights of the edges at the vertex that are not
loops. Any other entry is minus the sum of the weights of the edges between the two vertices. -/
noncomputable def lap [Fintype E] [CommRing R] (ends : E → Sym2 V) (w : E → R) : Matrix V V R :=
  Matrix.of fun u v =>
    if u = v then ∑ e with u ∈ ends e ∧ ¬ (ends e).IsDiag, w e else -∑ e with ends e = s(u, v), w e

/-- The Laplacian without the rows and columns of the vertices in `Z`. -/
noncomputable def redLap [Fintype E] [CommRing R] (ends : E → Sym2 V) (w : E → R) (Z : Finset V) :
    Matrix {v // v ∉ Z} {v // v ∉ Z} R :=
  (lap ends w).submatrix Subtype.val Subtype.val

/-- `Z` contains exactly one vertex of every connected component of the graph. -/
def IsRootSet [Fintype E] (ends : E → Sym2 V) (Z : Finset V) : Prop :=
  ∀ v, ∃! z, z ∈ Z ∧ conn ends univ v z

/-- The cokernel of the reduced Laplacian. If `Z` has one vertex in every component, this is the
sandpile group (for `R = ℤ`), the direct sum of the groups of the components. -/
abbrev Sandpile [Fintype V] [DecidableEq V] [Fintype E] [CommRing R] (ends : E → Sym2 V) (w : E → R)
    (Z : Finset V) : Type _ :=
  ({v // v ∉ Z} → R) ⧸ LinearMap.range (redLap ends w Z).mulVecLin

end TutteSandpile
