import JonesFitting.Forms
import JonesFitting.Tests

/-!
# Theorem A on small links

The numbers `Q(κ_1, κ_2; y_1, y_2)` are proved from the definition, and Theorem A turns them into the
values of `c_1`. The `#eval` lines compute the Jones polynomial independently, from the state sum.
-/

open Matrix Finset TauCeti Module

namespace JonesFitting

variable {n : ℕ}

/-- `(σ_1 σ_2) ^ 6`, with closure `T(3,6)`. -/
def torus36 : BraidWord (2 + 1) :=
  let d : BraidWord (2 + 1) := [(0, 1), (1, 1)]
  let f : BraidWord (2 + 1) := d ++ (d ++ d)
  f ++ f

#eval expansion torus36
#eval expansion torus44

/-! ### One step of the sum `Q`, for three and four strands -/

theorem step3_0 (w : List (Fin (2 + 1 - 1) × ℤˣ)) (a b c a' b' c' x y z x' y' z' : ℤ) :
    qForm (n := 2) ((0, 1) :: w) ![a, b, c] ![a', b', c'] ![x, y, z] ![x', y', z'] =
      (a * b' - b * a') * (x * y' - y * x') +
      qForm (n := 2) w ![2 * a + b, -a, c] ![2 * a' + b', -a', c'] ![y, 2 * y - x, z]
        ![y', 2 * y' - x', z'] := by
  have a0 : letterMat ((0, 1) : Fin (2 + 1 - 1) × ℤˣ) = !![2, -1, 0; 1, 0, 0; 0, 0, 1] := by decide
  have b0 : letterInv ((0, 1) : Fin (2 + 1 - 1) × ℤˣ) = !![0, 1, 0; -1, 2, 0; 0, 0, 1] := by decide
  have s0 : (BraidGroup.strand (0 : Fin (2 + 1 - 1)) : Fin (2 + 1)) = 0 := by decide
  have t0 : (BraidGroup.strandSucc (0 : Fin (2 + 1 - 1)) : Fin (2 + 1)) = 1 := by decide
  have h1 : ∀ a b c : ℤ, ![a, b, c] ᵥ* !![2, -1, 0; 1, 0, 0; 0, 0, 1] = ![2 * a + b, -a, c] := by
    intro a b c; ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_succ]; ring
  have h2 : ∀ a b c : ℤ, !![0, 1, 0; -1, 2, 0; 0, 0, 1] *ᵥ ![a, b, c] = ![b, 2 * b - a, c] := by
    intro a b c; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]; ring
  rw [qForm, a0, b0, s0, t0, h1, h1, h2, h2]
  simp

theorem step3_1 (w : List (Fin (2 + 1 - 1) × ℤˣ)) (a b c a' b' c' x y z x' y' z' : ℤ) :
    qForm (n := 2) ((1, 1) :: w) ![a, b, c] ![a', b', c'] ![x, y, z] ![x', y', z'] =
      (b * c' - c * b') * (y * z' - z * y') +
      qForm (n := 2) w ![a, 2 * b + c, -b] ![a', 2 * b' + c', -b'] ![x, z, 2 * z - y]
        ![x', z', 2 * z' - y'] := by
  have a0 : letterMat ((1, 1) : Fin (2 + 1 - 1) × ℤˣ) = !![1, 0, 0; 0, 2, -1; 0, 1, 0] := by decide
  have b0 : letterInv ((1, 1) : Fin (2 + 1 - 1) × ℤˣ) = !![1, 0, 0; 0, 0, 1; 0, -1, 2] := by decide
  have s0 : (BraidGroup.strand (1 : Fin (2 + 1 - 1)) : Fin (2 + 1)) = 1 := by decide
  have t0 : (BraidGroup.strandSucc (1 : Fin (2 + 1 - 1)) : Fin (2 + 1)) = 2 := by decide
  have h1 : ∀ a b c : ℤ, ![a, b, c] ᵥ* !![1, 0, 0; 0, 2, -1; 0, 1, 0] = ![a, 2 * b + c, -b] := by
    intro a b c; ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_succ]; ring
  have h2 : ∀ a b c : ℤ, !![1, 0, 0; 0, 0, 1; 0, -1, 2] *ᵥ ![a, b, c] = ![a, c, 2 * c - b] := by
    intro a b c; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]; ring
  rw [qForm, a0, b0, s0, t0, h1, h1, h2, h2]
  simp

theorem step4_0 (w : List (Fin (3 + 1 - 1) × ℤˣ)) (a b c d a' b' c' d' x y z u x' y' z' u' : ℤ) :
    qForm (n := 3) ((0, 1) :: w) ![a, b, c, d] ![a', b', c', d'] ![x, y, z, u] ![x', y', z', u'] =
      (a * b' - b * a') * (x * y' - y * x') +
      qForm (n := 3) w ![2 * a + b, -a, c, d] ![2 * a' + b', -a', c', d']
        ![y, 2 * y - x, z, u] ![y', 2 * y' - x', z', u'] := by
  have a0 : letterMat ((0, 1) : Fin (3 + 1 - 1) × ℤˣ) =
      !![2, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by decide
  have b0 : letterInv ((0, 1) : Fin (3 + 1 - 1) × ℤˣ) =
      !![0, 1, 0, 0; -1, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by decide
  have s0 : (BraidGroup.strand (0 : Fin (3 + 1 - 1)) : Fin (3 + 1)) = 0 := by decide
  have t0 : (BraidGroup.strandSucc (0 : Fin (3 + 1 - 1)) : Fin (3 + 1)) = 1 := by decide
  have h1 : ∀ a b c d : ℤ, ![a, b, c, d] ᵥ*
      !![2, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] = ![2 * a + b, -a, c, d] := by
    intro a b c d; ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_succ]; ring
  have h2 : ∀ x y z u : ℤ, !![0, 1, 0, 0; -1, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] *ᵥ
      ![x, y, z, u] = ![y, 2 * y - x, z, u] := by
    intro x y z u; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]; ring
  rw [qForm, a0, b0, s0, t0, h1, h1, h2, h2]
  simp

theorem step4_1 (w : List (Fin (3 + 1 - 1) × ℤˣ)) (a b c d a' b' c' d' x y z u x' y' z' u' : ℤ) :
    qForm (n := 3) ((1, 1) :: w) ![a, b, c, d] ![a', b', c', d'] ![x, y, z, u] ![x', y', z', u'] =
      (b * c' - c * b') * (y * z' - z * y') +
      qForm (n := 3) w ![a, 2 * b + c, -b, d] ![a', 2 * b' + c', -b', d']
        ![x, z, 2 * z - y, u] ![x', z', 2 * z' - y', u'] := by
  have a0 : letterMat ((1, 1) : Fin (3 + 1 - 1) × ℤˣ) =
      !![1, 0, 0, 0; 0, 2, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by decide
  have b0 : letterInv ((1, 1) : Fin (3 + 1 - 1) × ℤˣ) =
      !![1, 0, 0, 0; 0, 0, 1, 0; 0, -1, 2, 0; 0, 0, 0, 1] := by decide
  have s0 : (BraidGroup.strand (1 : Fin (3 + 1 - 1)) : Fin (3 + 1)) = 1 := by decide
  have t0 : (BraidGroup.strandSucc (1 : Fin (3 + 1 - 1)) : Fin (3 + 1)) = 2 := by decide
  have h1 : ∀ a b c d : ℤ, ![a, b, c, d] ᵥ*
      !![1, 0, 0, 0; 0, 2, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1] = ![a, 2 * b + c, -b, d] := by
    intro a b c d; ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_succ]; ring
  have h2 : ∀ x y z u : ℤ, !![1, 0, 0, 0; 0, 0, 1, 0; 0, -1, 2, 0; 0, 0, 0, 1] *ᵥ
      ![x, y, z, u] = ![x, z, 2 * z - y, u] := by
    intro x y z u; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]; ring
  rw [qForm, a0, b0, s0, t0, h1, h1, h2, h2]
  simp

theorem step4_2 (w : List (Fin (3 + 1 - 1) × ℤˣ)) (a b c d a' b' c' d' x y z u x' y' z' u' : ℤ) :
    qForm (n := 3) ((2, 1) :: w) ![a, b, c, d] ![a', b', c', d'] ![x, y, z, u] ![x', y', z', u'] =
      (c * d' - d * c') * (z * u' - u * z') +
      qForm (n := 3) w ![a, b, 2 * c + d, -c] ![a', b', 2 * c' + d', -c']
        ![x, y, u, 2 * u - z] ![x', y', u', 2 * u' - z'] := by
  have a0 : letterMat ((2, 1) : Fin (3 + 1 - 1) × ℤˣ) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, -1; 0, 0, 1, 0] := by decide
  have b0 : letterInv ((2, 1) : Fin (3 + 1 - 1) × ℤˣ) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 2] := by decide
  have s0 : (BraidGroup.strand (2 : Fin (3 + 1 - 1)) : Fin (3 + 1)) = 2 := by decide
  have t0 : (BraidGroup.strandSucc (2 : Fin (3 + 1 - 1)) : Fin (3 + 1)) = 3 := by decide
  have h1 : ∀ a b c d : ℤ, ![a, b, c, d] ᵥ*
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, -1; 0, 0, 1, 0] = ![a, b, 2 * c + d, -c] := by
    intro a b c d; ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_succ]; ring
  have h2 : ∀ x y z u : ℤ, !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 2] *ᵥ
      ![x, y, z, u] = ![x, y, u, 2 * u - z] := by
    intro x y z u; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]; ring
  rw [qForm, a0, b0, s0, t0, h1, h1, h2, h2]
  simp

/-! ### `T(3,6)`: nullity 2, `|Tors| = 1`, `Q = 12` -/

theorem qForm_torus36 : qForm torus36 ![0, 1, 0] ![0, 0, 1] ![0, 1, 0] ![0, 0, 1] = 12 := by
  simp only [torus36, List.cons_append, List.nil_append, step3_0, step3_1]
  norm_num [qForm]

theorem burauInt_torus36 : burauInt torus36 = 1 := by
  have h1 : burauInt ([(0, 1), (1, 1)] : BraidWord (2 + 1)) = !![2, -2, 1; 1, 0, 0; 0, 1, 0] := by
    rw [show ([(0, 1), (1, 1)] : BraidWord (2 + 1)) = [(0, 1)] ++ [(1, 1)] from rfl,
      burauInt_append, burauInt_single, burauInt_single]
    decide
  rw [torus36, burauInt_append, burauInt_append, burauInt_append, h1]
  decide

/-- **The Jones polynomial of `T(3,6)` has `c_0 = 0` and `c_1 = ± 12`**, by Theorem A. -/
theorem torus36_coeff (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion torus36.closure.jonesPolynomial m c) :
    c.coeff 0 = 0 ∧ (c.coeff 1).natAbs = 12 := by
  let e : Fin 2 ≃ Fin 0 ⊕ Fin (2 * 1) := (finSumFinEquiv (m := 0) (n := 2 * 1)).symm
  have hN : redMat torus36 = 0 := by rw [redMat, burauInt_torus36]; decide
  have hs : IsSplit (r := Fin 0) (ν := 2 * 1) (redMat torus36) 1 1 e 0 := by
    rw [hN]; ext a b; rcases a with a | a <;> rcases b with b | b <;> simp
  obtain ⟨h1, h2⟩ := theoremA_split (j := 1) torus36 hs (by simp) (by simp) m c hV
  refine ⟨h1 0 (by norm_num), ?_⟩
  rw [pow_one, top_tensorQ_two] at h2
  have k0 : ext0 (leftVec (1 : Matrix (Fin 2) (Fin 2) ℤ) e) 0 = ![0, 1, 0] := by decide
  have k1 : ext0 (leftVec (1 : Matrix (Fin 2) (Fin 2) ℤ) e) 1 = ![0, 0, 1] := by decide
  have l0 : ext0 (rightVec (1 : Matrix (Fin 2) (Fin 2) ℤ) e) 0 = ![0, 1, 0] := by decide
  have l1 : ext0 (rightVec (1 : Matrix (Fin 2) (Fin 2) ℤ) e) 1 = ![0, 0, 1] := by decide
  rw [k0, k1, l0, l1, qForm_torus36] at h2
  simpa using h2

/-! ### `T(4,4)`: nullity 2, `|Tors| = 2`, `Q = ± 6` -/

theorem qForm_torus44 :
    qForm torus44 ![0, -1, 1, 0] ![0, 0, -1, 1] ![0, 1, 1, 0] ![0, 0, 1, 1] = 6 := by
  simp only [torus44, List.cons_append, List.nil_append, step4_0, step4_1, step4_2]
  norm_num [qForm]

/-- **The Jones polynomial of `T(4,4)` has `c_0 = 0` and `c_1 = ± 12`**, by Theorem A. -/
theorem torus44_coeff_exact (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion torus44.closure.jonesPolynomial m c) :
    c.coeff 0 = 0 ∧ (c.coeff 1).natAbs = 12 := by
  let U : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; -1, 1, 0; 0, -1, 1]
  let V : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
  let e : Fin 3 ≃ Fin 1 ⊕ Fin (2 * 1) := (finSumFinEquiv (m := 1) (n := 2 * 1)).symm
  have hs : IsSplit (r := Fin 1) (ν := 2 * 1) (redMat torus44) U V e !![2] := by
    rw [IsSplit, redMat, burauInt_torus44]; decide
  obtain ⟨h1, h2⟩ := theoremA_split (j := 1) torus44 hs (by decide) (by decide) m c hV
  refine ⟨h1 0 (by norm_num), ?_⟩
  rw [pow_one, top_tensorQ_two] at h2
  have k0 : ext0 (leftVec U e) 0 = ![0, -1, 1, 0] := by decide
  have k1 : ext0 (leftVec U e) 1 = ![0, 0, -1, 1] := by decide
  have l0 : ext0 (rightVec V e) 0 = ![0, 1, 1, 0] := by decide
  have l1 : ext0 (rightVec V e) 1 = ![0, 0, 1, 1] := by decide
  rw [k0, k1, l0, l1, qForm_torus44] at h2
  simpa using h2

/-! ### The split union of a trefoil and two unknots: nullity 2, `|Tors| = 3`, `Q = 0` -/

/-- `σ_1 ^ 3` on four strands. -/
def splitTrefoil : BraidWord (3 + 1) := [(0, 1)] ++ ([(0, 1)] ++ [(0, 1)])

/-- For the split union Theorem A gives `c_0 = c_1 = 0`. This agrees with the known value: every split
unknot multiplies the Jones polynomial by a multiple of `x`. -/
theorem splitTrefoil_coeff (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion splitTrefoil.closure.jonesPolynomial m c) : c.coeff 0 = 0 ∧ c.coeff 1 = 0 := by
  let e : Fin 3 ≃ Fin 1 ⊕ Fin (2 * 1) := (finSumFinEquiv (m := 1) (n := 2 * 1)).symm
  have hs : IsSplit (r := Fin 1) (ν := 2 * 1) (redMat splitTrefoil) 1 1 e !![3] := by
    rw [IsSplit, redMat, splitTrefoil, burauInt_append, burauInt_append, burauInt_single]; decide
  obtain ⟨h1, h2⟩ := theoremA_split (j := 1) splitTrefoil hs (by simp) (by simp) m c hV
  refine ⟨h1 0 (by norm_num), ?_⟩
  rw [pow_one, top_tensorQ_two] at h2
  have k0 : ext0 (leftVec (1 : Matrix (Fin 3) (Fin 3) ℤ) e) 0 = ![0, 0, 1, 0] := by decide
  have k1 : ext0 (leftVec (1 : Matrix (Fin 3) (Fin 3) ℤ) e) 1 = ![0, 0, 0, 1] := by decide
  have l0 : ext0 (rightVec (1 : Matrix (Fin 3) (Fin 3) ℤ) e) 0 = ![0, 0, 1, 0] := by decide
  have l1 : ext0 (rightVec (1 : Matrix (Fin 3) (Fin 3) ℤ) e) 1 = ![0, 0, 0, 1] := by decide
  have hq : qForm splitTrefoil ![0, 0, 1, 0] ![0, 0, 0, 1] ![0, 0, 1, 0] ![0, 0, 0, 1] = 0 := by
    simp only [splitTrefoil, List.cons_append, List.nil_append, step4_0]
    norm_num [qForm]
  rw [k0, k1, l0, l1, hq] at h2
  simpa using h2

end JonesFitting
