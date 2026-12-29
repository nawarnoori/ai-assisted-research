import PaperB.U
import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# The diagrams `K(n, β)` have one component

The Kauffman bracket at `A = 1` is, up to a sign, `2 ^ (c - 1)`, where `c` is the number of components.
So a diagram is a knot diagram exactly when its bracket at `A = 1` is odd. For a pure braid `β` the
bracket formula gives an odd number.
-/

open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb TauCeti.BraidGroup

namespace PaperB

section Naturality

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Rˣ)

theorem map_inv_val : f ((a⁻¹ : Rˣ) : R) = (((Units.map (f : R →* S) a)⁻¹ : Sˣ) : S) := by
  rw [← map_inv]; rfl

theorem map_delta : f (jonesDelta a) = jonesDelta (Units.map (f : R →* S) a) := by
  rw [jonesDelta_def, jonesDelta_def, map_neg, map_add, map_pow, map_pow, map_inv_val]; rfl

/-- The Kauffman bracket is compatible with ring homomorphisms. -/
theorem map_bracket {n : ℕ} (D : PDCode n) :
    f (D.kauffmanBracket a) = D.kauffmanBracket (Units.map (f : R →* S) a) := by
  rw [kauffmanBracket_def, kauffmanBracket_def, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_pow, map_delta]
  congr 1
  rw [stateWeight_def, stateWeight_def]
  push_cast
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases s i
  · exact map_inv_val f a
  · rfl

theorem map_mat (w : BraidWord 4) : ∀ i j,
    f (mat a w.toBraid i j) = mat (Units.map (f : R →* S) a) w.toBraid i j := by
  have h3 : ∀ k i j, f (mat3 (jonesDelta a) k i j) =
      mat3 (jonesDelta (Units.map (f : R →* S) a)) k i j := by
    intro k i j
    rw [mat3_apply, mat3_apply, ← map_delta f a]
    split_ifs
    · fin_cases k <;> fin_cases j <;> simp [gram, -jonesDelta_def]
    · exact map_zero f
  have h1 : ∀ i j, f ((1 : Matrix (Fin 3) (Fin 3) R) i j) = (1 : Matrix (Fin 3) (Fin 3) S) i j := by
    intro i j; simp only [Matrix.one_apply]; split_ifs <;> simp
  induction w with
  | nil => intro i j; rw [BraidWord.toBraid_nil, mat_one, mat_one, h1]
  | cons x w ih =>
    obtain ⟨k, ε⟩ := x
    have hx : ∀ i j, f (mat a (sigma k ^ (ε : ℤ)) i j) =
        mat (Units.map (f : R →* S) a) (sigma k ^ (ε : ℤ)) i j := by
      intro i j
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [Units.val_one, zpow_one, mat_pos, mat_pos]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, h1, h3,
          map_inv_val]
        rfl
      · rw [Units.val_neg, Units.val_one, zpow_neg_one, mat_neg, mat_neg]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, h1, h3,
          map_inv_val]
        rfl
    intro i j
    rw [BraidWord.toBraid_cons, mat_mul, mat_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hx, ih]

theorem map_chi (w : BraidWord 4) :
    f (chi a w.toBraid) = chi (Units.map (f : R →* S) a) w.toBraid := by
  have h := map_mat f a w
  change f (jonesDelta a * mat a w.toBraid 0 1 + mat a w.toBraid 1 1 - 1) = _
  rw [map_sub, map_add, map_mul, h, h, map_one, map_delta]
  rfl

end Naturality

/-- **A diagram whose bracket at `A = 1` is odd is a diagram of a knot.** -/
theorem componentCount_eq_one {n : ℕ} (hn : n ≠ 0) (D : PDCode n)
    (h : D.kauffmanBracket (1 : (ZMod 2)ˣ) = 1) : D.componentCount = 1 := by
  have h1 : -2 * D.kauffmanBracket (1 : ℤˣ) =
      (-1) ^ (n + D.componentCount) * 2 ^ D.componentCount := by
    rw [← sum_neg_two_pow_stateLoopCount, kauffmanBracket_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hw : ((stateWeight s (1 : ℤˣ) : ℤˣ) : ℤ) = 1 := by
      rw [stateWeight_def]; simp
    have hd : jonesDelta (1 : ℤˣ) = -2 := by rw [jonesDelta_def]; simp
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (D.one_le_stateLoopCount hn s)
    rw [hw, hd, hk, one_mul, Nat.add_sub_cancel_left, pow_add, pow_one]
  have h2 : ((D.kauffmanBracket (1 : ℤˣ) : ℤ) : ZMod 2) = 1 := by
    have := map_bracket (Int.castRingHom (ZMod 2)) (1 : ℤˣ) D
    rw [map_one, h] at this
    exact this
  have h3 : ¬ (2 : ℤ) ∣ D.kauffmanBracket (1 : ℤˣ) := by
    intro hd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast hd)] at h2
    exact absurd h2 (by decide)
  have hpos := D.componentCount_pos hn
  by_contra hne
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ D.componentCount by omega)
  apply h3
  refine ⟨-((-1) ^ (n + D.componentCount) * 2 ^ k), ?_⟩
  rw [hk, pow_add 2 2 k, ← hk] at h1
  linarith

/-- The vector `e_j + e_{j+1}` over the field with two elements. -/
def edgeVec (p : Fin 4) (j : Fin 3) : ZMod 2 := if p = j.castSucc ∨ p = j.succ then 1 else 0

/-- At `A = 1`, modulo 2, the action on `M` is the permutation of the strands on the sums
`e_j + e_{j+1}`. -/
theorem edgeVec_mat (w : BraidWord 4) : ∀ p k,
    ∑ j, edgeVec p j * mat (1 : (ZMod 2)ˣ) w.toBraid j k =
      edgeVec ((permHom 4 w.toBraid)⁻¹ p) k := by
  induction w with
  | nil =>
    intro p k
    rw [BraidWord.toBraid_nil, mat_one, map_one]
    simp [Matrix.one_apply]
  | cons x w ih =>
    obtain ⟨i, ε⟩ := x
    intro p k
    have e : permHom 4 (sigma i ^ (ε : ℤ)) = transposition i := by
      rw [map_zpow, permHom_sigma]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · rw [Units.val_neg, Units.val_one, zpow_neg_one, inv_eq_iff_mul_eq_one]
        exact transposition_mul_self i
    have hd : jonesDelta (1 : (ZMod 2)ˣ) = 0 := by rw [jonesDelta_def]; decide
    have hx : mat (1 : (ZMod 2)ˣ) (sigma i ^ (ε : ℤ)) = 1 + mat3 0 i := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [Units.val_one, zpow_one, mat_pos, hd]; simp
      · rw [Units.val_neg, Units.val_one, zpow_neg_one, mat_neg, hd]; simp
    have key : ∀ l, ∑ j, edgeVec p j * (1 + mat3 (0 : ZMod 2) i) j l =
        edgeVec (transposition i p) l := by
      intro l
      have ht : transposition i = Equiv.swap ((![0, 1, 2] : Fin 3 → Fin 4) i)
          ((![1, 2, 3] : Fin 3 → Fin 4) i) := by
        rw [transposition_eq_swap, strand4, strandSucc4]
      rw [ht]
      simp only [Matrix.add_apply, mat3_apply, Matrix.one_apply]
      clear * -
      revert i p l
      decide +kernel
    rw [BraidWord.toBraid_cons, map_mul, e, mul_inv_rev, Equiv.Perm.mul_apply,
      inv_eq_iff_mul_eq_one.2 (transposition_mul_self i), ← ih, mat_mul, hx]
    simp only [← key, Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-- For a pure braid, `χ` vanishes at `A = 1`. -/
theorem chi_one_of_pure {w : BraidWord 4} (h : w.toBraid ∈ pureSubgroup 4) :
    chi (1 : (ZMod 2)ˣ) w.toBraid = 0 := by
  have h1 := edgeVec_mat w
  rw [mem_pureSubgroup.1 h, inv_one] at h1
  have h2 := h1 0 1
  have h3 := h1 1 1
  have hd : jonesDelta (1 : (ZMod 2)ˣ) = 0 := by rw [jonesDelta_def]; decide
  change jonesDelta _ * mat 1 w.toBraid 0 1 + mat 1 w.toBraid 1 1 - 1 = 0
  simp only [Fin.sum_univ_three, edgeVec, Equiv.Perm.one_apply] at h2 h3
  simp [Fin.ext_iff] at h2 h3
  rw [hd, zero_mul, zero_add]
  rw [h2, zero_add] at h3
  rw [h3, sub_self]

theorem length_code (n : ℕ) (w : BraidWord 4) : (closureCode (knotWord n w)).1 ≠ 0 := by
  have h := fst_resolveHooks (knotWord n w) 0 (braidCode (base (knotWord n w)))
    (by simp [braidCode, base])
  have h2 : ∀ W W' : TangleWord 4, crossings (W ++ W') = crossings W + crossings W' := by
    intro W W'
    induction W with
    | nil => simp [crossings]
    | cons x W ih => cases x <;> simp [crossings, ih] <;> omega
  change (resolveHooks _ 0 _).1 ≠ 0
  rw [h, knotWord, restWord, h2]
  simp only [crossings, h2]
  omega

end PaperB
