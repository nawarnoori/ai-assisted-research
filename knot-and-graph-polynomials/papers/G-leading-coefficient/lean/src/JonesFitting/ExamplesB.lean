import JonesFitting.TheoremB
import JonesFitting.Examples

/-!
# Theorem B on small links

For nullity 1 the formula is written as an explicit sum of numbers (`theoremB_one`), and it is proved
that a split union of a trefoil and an unknot has `c_1 = ± 3`. The file `TestsB`
compares the right side of Theorem B with the state sum, for nullity 1 and 3.
-/

open Matrix Finset TauCeti Module

namespace JonesFitting

variable {n : ℕ}

/-! ### Nullity 1 -/

/-- `det C · g(f, ψ)`, with the Burau matrix `B` as an argument. -/
def gVal (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (G : Matrix (Fin n) (Fin n) ℤ)
    (f ψ : Fin (n + 1) → ℤ) : ℤ :=
  (fun a : Fin n => (ψ ᵥ* B) a.succ) ⬝ᵥ (G *ᵥ fun a : Fin n => f a.succ)

/-- The contribution of a letter to `Top (dA)` for nullity 1. -/
def letterVal (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (κ y : Fin (n + 1) → ℤ) (m : BLetter n) : ℤ :=
  d * (if m.s = 1 then -((κ ⬝ᵥ (m.p.1 + m.q.1)) * (m.q.2 ⬝ᵥ y))
    else (κ ⬝ᵥ (m.p.1 + m.q.1)) * (m.p.2 ⬝ᵥ y)) +
  m.s * (gVal B G m.q.1 m.p.2 * ((κ ⬝ᵥ m.p.1) * (m.q.2 ⬝ᵥ y)) +
    gVal B G m.p.1 m.q.2 * ((κ ⬝ᵥ m.q.1) * (m.p.2 ⬝ᵥ y)) -
    gVal B G m.p.1 m.p.2 * ((κ ⬝ᵥ m.q.1) * (m.q.2 ⬝ᵥ y)) -
    gVal B G m.q.1 m.q.2 * ((κ ⬝ᵥ m.p.1) * (m.p.2 ⬝ᵥ y)))

theorem cTop_one (κ y : Fin 1 → Fin (n + 1) → ℤ) (p : Pair (n + 1)) :
    cTop κ y (cPair p) = (κ 0 ⬝ᵥ p.1) * (p.2 ⬝ᵥ y 0) := by
  have h := cTop_prod κ y [p]
  rw [top_pairsElt κ y [p] rfl] at h
  simpa using h

/-- `Top (dA)` for nullity 1 as an explicit sum. -/
theorem cTop_oddA (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (κ y : Fin 1 → Fin (n + 1) → ℤ) :
    cTop κ y (oddA w G d) = -(d * (κ 0 ⬝ᵥ y 0)) +
      ((letters w).map (letterVal (burauInt w) G d (κ 0) (y 0))).sum := by
  have h1 : cTop κ y (∑ k : Fin (n + 1), cPair (Pi.single k 1, Pi.single k 1)) = κ 0 ⬝ᵥ y 0 := by
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cTop_one, dotProduct_single_one, single_one_dotProduct]
  have h2 : ∀ Λ : List (BLetter n), d * cTop κ y (Λ.map derA).sum +
      cTop κ y (Λ.map fun m => (m.s : PairRing (n + 1)) * ownA w G m).sum =
        (Λ.map (letterVal (burauInt w) G d (κ 0) (y 0))).sum := by
    intro Λ
    induction Λ with
    | nil => simp
    | cons m Λ ih =>
      have h3 : cTop κ y (derA m) = if m.s = 1 then -((κ 0 ⬝ᵥ (m.p.1 + m.q.1)) * (m.q.2 ⬝ᵥ y 0))
          else (κ 0 ⬝ᵥ (m.p.1 + m.q.1)) * (m.p.2 ⬝ᵥ y 0) := by
        rw [derA]; split_ifs <;> simp only [map_neg, cTop_one]
      have h4 : cTop κ y ((m.s : PairRing (n + 1)) * ownA w G m) =
          m.s * (gVal (burauInt w) G m.q.1 m.p.2 * ((κ 0 ⬝ᵥ m.p.1) * (m.q.2 ⬝ᵥ y 0)) +
            gVal (burauInt w) G m.p.1 m.q.2 * ((κ 0 ⬝ᵥ m.q.1) * (m.p.2 ⬝ᵥ y 0)) -
            gVal (burauInt w) G m.p.1 m.p.2 * ((κ 0 ⬝ᵥ m.q.1) * (m.q.2 ⬝ᵥ y 0)) -
            gVal (burauInt w) G m.q.1 m.q.2 * ((κ 0 ⬝ᵥ m.p.1) * (m.p.2 ⬝ᵥ y 0))) := by
        rw [cTop_int_mul, ownA, map_sub, map_sub, map_add, cTop_int_mul, cTop_int_mul, cTop_int_mul,
          cTop_int_mul, cTop_one, cTop_one, cTop_one, cTop_one]
        rfl
      simp only [List.map_cons, List.sum_cons, map_add, h3, h4, letterVal]
      linear_combination ih
  rw [oddA, map_add, cTop_int_mul, map_add, map_neg, h1]
  linear_combination h2 (letters w)

/-- **Theorem B for nullity 1, as an explicit sum over the crossings.** -/
theorem theoremB_one {r : Type} [Fintype r] [DecidableEq r] (w : BraidWord (n + 1))
    {U V : Matrix (Fin n) (Fin n) ℤ} {e : Fin n ≃ r ⊕ Fin (2 * 0 + 1)} {C : Matrix r r ℤ}
    (h : IsSplit (redMat w) U V e C) (hU : IsUnit U.det) (hV' : IsUnit V.det) (hC : C.det ≠ 0) (m : ℤ)
    (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    c.coeff 0 = 0 ∧ (c.coeff 1).natAbs =
      (-(C.det * (ext0 (leftVec U e) 0 ⬝ᵥ ext0 (rightVec V e) 0)) +
        ((letters w).map (letterVal (burauInt w) (greenMat U V e C) C.det (ext0 (leftVec U e) 0)
          (ext0 (rightVec V e) 0))).sum).natAbs := by
  obtain ⟨h1, ε, h2⟩ := theoremB_split w h hU hV' hC m c hV
  refine ⟨h1 0 (by norm_num), ?_⟩
  have h3 := cTop_oddA w (greenMat U V e C) C.det (ext0 (leftVec U e)) (ext0 (rightVec V e))
  rw [← h3]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, zero_smul, add_zero, zero_add] at h2
  rw [h2, Int.natAbs_mul, Int.units_natAbs, one_mul]
  rfl

/-- `σ_1 ^ 3` on three strands: the split union of a trefoil and an unknot. -/
def trefoilUnknot : BraidWord (2 + 1) := [(0, 1)] ++ ([(0, 1)] ++ [(0, 1)])

/-- **The split union of a trefoil and an unknot has `c_0 = 0` and `c_1 = ± 3`**, by Theorem B. The
number `3` is the determinant of the trefoil. -/
theorem trefoilUnknot_coeff (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion trefoilUnknot.closure.jonesPolynomial m c) :
    c.coeff 0 = 0 ∧ (c.coeff 1).natAbs = 3 := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin (2 * 0 + 1) := (finSumFinEquiv (m := 1) (n := 2 * 0 + 1)).symm
  have hB : burauInt trefoilUnknot = !![4, -3, 0; 3, -2, 0; 0, 0, 1] := by
    rw [trefoilUnknot, burauInt_append, burauInt_append, burauInt_single]; decide
  have hs : IsSplit (r := Fin 1) (ν := 2 * 0 + 1) (redMat trefoilUnknot) 1 1 e !![3] := by
    rw [IsSplit, redMat, hB]; decide
  obtain ⟨h1, h2⟩ := theoremB_one trefoilUnknot hs (by simp) (by simp) (by decide) m c hV
  refine ⟨h1, h2.trans ?_⟩
  rw [hB]
  decide +kernel

end JonesFitting
