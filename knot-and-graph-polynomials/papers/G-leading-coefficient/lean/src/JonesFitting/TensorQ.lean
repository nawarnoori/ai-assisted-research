import JonesFitting.Pairs

/-!
# The tensor `Q` of a braid word

`tensorQ w` is defined by the cocycle rule `eq:cocycle` of the paper, `Q_{ββ'} = Q_β + b(β) Q_{β'}` with
`Q_{σ_i^{±1}} = ± e_i e_{i+1} e*_{i+1} e*_i`. Its power `Q ^ m` is `m!` times a sum over the choices of
`m` crossings (`tensorQ_pow`).
-/

open Matrix Finset TauCeti TauCeti.KnotTheory

namespace JonesFitting

variable {n : ℕ}

/-- The integer Burau matrix at `t = -1` of a letter `σ_i^{±1}`. For `σ_i` it is the map
`y ↦ y - (y_{i+1} - y_i) (e_i + e_{i+1})` of the paper, `eq:bi`. -/
def letterMat (l : Fin (n + 1 - 1) × ℤˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  if l.2 = 1 then blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) 2 (-1) 1 0
  else blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) 0 1 (-1) 2

/-- The inverse of `letterMat l`: the matrix of the inverse letter. -/
def letterInv (l : Fin (n + 1 - 1) × ℤˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  letterMat (l.1, -l.2)

theorem letterMat_one (i : Fin (n + 1 - 1)) : letterMat (i, 1) =
    blk (BraidGroup.strand i) (BraidGroup.strandSucc i) 2 (-1) 1 0 := by simp [letterMat]

theorem letterMat_neg_one (i : Fin (n + 1 - 1)) : letterMat (i, -1) =
    blk (BraidGroup.strand i) (BraidGroup.strandSucc i) 0 1 (-1) 2 := by simp [letterMat]

/-- The product of two block matrices at the same place. -/
theorem blk_mul {R : Type*} [CommRing R] {m : ℕ} {j k : Fin m} (hjk : j ≠ k)
    (p p' r r' q q' s s' : R) : blk j k p p' r r' * blk j k q q' s s' =
      blk j k (p * q + p' * s) (p * q' + p' * s') (r * q + r' * s) (r * q' + r' * s') := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  have h1 := blk_single hjk p p' r r'
  have h2 := blk_single hjk q q' s s'
  have h3 := blk_single hjk (p * q + p' * s) (p * q' + p' * s') (r * q + r' * s) (r * q' + r' * s')
  rw [← mulVec_mulVec]
  by_cases hj : l = j
  · subst hj
    rw [h2.1, h3.1, mulVec_add, mulVec_smul, mulVec_smul, h1.1, h1.2.1]; module
  · by_cases hk : l = k
    · subst hk
      rw [h2.2.1, h3.2.1, mulVec_add, mulVec_smul, mulVec_smul, h1.1, h1.2.1]; module
    · rw [h2.2.2 l hj hk, h3.2.2 l hj hk, h1.2.2 l hj hk]

theorem blk_one {R : Type*} [CommRing R] {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    blk j k (1 : R) 0 0 1 = 1 := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  have h1 := blk_single hjk (1 : R) 0 0 1
  rw [one_mulVec]
  by_cases hj : l = j
  · subst hj; rw [h1.1]; simp
  · by_cases hk : l = k
    · subst hk; rw [h1.2.1]; simp
    · rw [h1.2.2 l hj hk]

theorem letterInv_mul (l : Fin (n + 1 - 1) × ℤˣ) : letterInv l * letterMat l = 1 := by
  obtain ⟨i, ε⟩ := l
  have h := BraidGroup.strand_ne_strandSucc i
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [letterInv, letterMat_neg_one, letterMat_one, blk_mul h, ← blk_one h]; norm_num
  · rw [letterInv, neg_neg, letterMat_neg_one, letterMat_one, blk_mul h, ← blk_one h]; norm_num

theorem burauInt_nil : burauInt ([] : BraidWord (n + 1)) = 1 := by
  rw [burauInt, BraidWord.toBraid_nil, map_one, Units.val_one]

theorem burauInt_letter (l : Fin (n + 1 - 1) × ℤˣ) :
    (burau (n + 1) (-1 : ℤˣ) (BraidGroup.sigma l.1 ^ (l.2 : ℤ)) : GL (Fin (n + 1)) ℤ).val =
      letterMat l := by
  obtain ⟨i, ε⟩ := l
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one, burau_sigma, coe_burauGL, Units.val_neg, Units.val_one,
      burauMatrix_neg_one, letterMat_one]
  · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv, burau_sigma,
      Matrix.coe_units_inv, coe_burauGL, inv_burauMatrix, inv_burauMatrix_neg_one, letterMat_neg_one]

theorem burauInt_cons (l : Fin (n + 1 - 1) × ℤˣ) (w : BraidWord (n + 1)) :
    burauInt (l :: w : List _) = letterMat l * burauInt w := by
  rw [← burauInt_letter, burauInt, burauInt, BraidWord.toBraid_cons, map_mul, Units.val_mul]

/-- An invertible matrix `g` acts on pairs by `f ↦ g f` and `ψ ↦ ψ ∘ g⁻¹`. -/
def actPair (l : Fin (n + 1 - 1) × ℤˣ) (p : Pair (n + 1)) : Pair (n + 1) :=
  (letterMat l *ᵥ p.1, p.2 ᵥ* letterInv l)

/-- The action of a letter on the exterior algebra of `M ⊕ M*`. -/
noncomputable def act (l : Fin (n + 1 - 1) × ℤˣ) : PairAlg (n + 1) →ₐ[ℤ] PairAlg (n + 1) :=
  ExteriorAlgebra.map ((letterMat l).mulVecLin.prodMap (letterInv l).vecMulLinear)

theorem act_pairElt (l : Fin (n + 1 - 1) × ℤˣ) (p : Pair (n + 1)) :
    act l (pairElt p) = pairElt (actPair l p) := by
  simp [act, pairElt, actPair, ExteriorAlgebra.map_apply_ι]

theorem act_pairsElt (l : Fin (n + 1 - 1) × ℤˣ) (L : List (Pair (n + 1))) :
    act l (pairsElt L) = pairsElt (L.map (actPair l)) := by
  rw [pairsElt, pairsElt, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => act_pairElt l p

/-- The two pairs `e_i e*_i` and `e_{i+1} e*_{i+1}` of a crossing. -/
def cutPairs (i : Fin (n + 1 - 1)) : List (Pair (n + 1)) :=
  [(Pi.single (BraidGroup.strand i) 1, Pi.single (BraidGroup.strand i) 1),
    (Pi.single (BraidGroup.strandSucc i) 1, Pi.single (BraidGroup.strandSucc i) 1)]

/-- **The tensor `Q` of a braid word**, by the cocycle rule `eq:cocycle` of the paper. -/
noncomputable def tensorQ : BraidWord (n + 1) → PairAlg (n + 1)
  | [] => 0
  | l :: w => (l.2 : ℤ) • pairsElt (cutPairs l.1) + act l (tensorQ w)

/-- The choices of some crossings of a word. Each choice gives a sign and a list of pairs. -/
def choices : BraidWord (n + 1) → List (ℤ × List (Pair (n + 1)))
  | [] => [(1, [])]
  | l :: w => (choices w).map (fun t => (t.1, t.2.map (actPair l))) ++
      (choices w).map fun t => ((l.2 : ℤ) * t.1, cutPairs l.1 ++ t.2.map (actPair l))

theorem pairsElt_append (L L' : List (Pair (n + 1))) :
    pairsElt (L ++ L') = pairsElt L * pairsElt L' := by simp [pairsElt]

theorem cut_sq (i : Fin (n + 1 - 1)) :
    pairsElt (cutPairs i) * pairsElt (cutPairs i) = 0 := by
  simp only [cutPairs, pairsElt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  generalize ((Pi.single (BraidGroup.strand i) 1, Pi.single (BraidGroup.strand i) 1) :
    Pair (n + 1)) = p
  generalize ((Pi.single (BraidGroup.strandSucc i) 1, Pi.single (BraidGroup.strandSucc i) 1) :
    Pair (n + 1)) = q
  rw [mul_assoc, (commute_pairElt q _).eq, mul_assoc, pairElt_mul_self, mul_zero, mul_zero]

theorem commute_cut (i : Fin (n + 1 - 1)) (z : PairAlg (n + 1)) :
    Commute (pairsElt (cutPairs i)) z := by
  simp only [cutPairs, pairsElt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact (commute_pairElt _ z).mul_left (commute_pairElt _ z)

/-- The power of a sum of two commuting elements, the first of square `0`. -/
theorem add_pow_of_sq_zero {A : Type*} [Ring A] {a b : A} (hab : Commute a b) (ha : a * a = 0)
    (m : ℕ) : (a + b) ^ (m + 1) = b ^ (m + 1) + (m + 1) • (a * b ^ m) := by
  induction m with
  | zero => simp [add_comm]
  | succ m ih =>
    rw [pow_succ', ih, add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc a a,
      ha, zero_mul, smul_zero, add_zero, ← pow_succ' b, ← mul_assoc b a, ← hab.eq, mul_assoc,
      ← pow_succ' b, add_smul (m + 1) 1]
    rw [one_smul]; abel

/-- The part of the sum over all choices in which exactly `m` crossings are chosen. -/
noncomputable def choiceSum (w : BraidWord (n + 1)) (m : ℕ) : PairAlg (n + 1) :=
  ((choices w).map fun t => if t.2.length = 2 * m then t.1 • pairsElt t.2 else 0).sum

theorem choiceSum_cons_zero (l : Fin (n + 1 - 1) × ℤˣ) (w : BraidWord (n + 1)) :
    choiceSum (l :: w : List _) 0 = act l (choiceSum w 0) := by
  rw [choiceSum, choices, List.map_append, List.sum_append, List.map_map, List.map_map, choiceSum,
    map_list_sum, List.map_map]
  have h0 : (List.map ((fun t : ℤ × List (Pair (n + 1)) =>
      if t.2.length = 2 * 0 then t.1 • pairsElt t.2 else 0) ∘
        fun t => ((l.2 : ℤ) * t.1, cutPairs l.1 ++ t.2.map (actPair l))) (choices w)).sum = 0 := by
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
    simp [cutPairs]
  rw [h0, add_zero]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, List.length_map]
  split_ifs
  · rw [map_smul, act_pairsElt]
  · rw [map_zero]

theorem choiceSum_cons_succ (l : Fin (n + 1 - 1) × ℤˣ) (w : BraidWord (n + 1)) (m : ℕ) :
    choiceSum (l :: w : List _) (m + 1) = act l (choiceSum w (m + 1)) +
      ((l.2 : ℤ) • pairsElt (cutPairs l.1)) * act l (choiceSum w m) := by
  rw [choiceSum, choices, List.map_append, List.sum_append, List.map_map, List.map_map, choiceSum,
    choiceSum, map_list_sum, map_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
  congr 2
  · refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, List.length_map]
    split_ifs
    · rw [map_smul, act_pairsElt]
    · rw [map_zero]
  · refine List.map_congr_left fun t _ => ?_
    have hc : (cutPairs l.1 ++ t.2.map (actPair l)).length = 2 * (m + 1) ↔ t.2.length = 2 * m := by
      simp [cutPairs]; omega
    simp only [Function.comp_apply, hc]
    split_ifs
    · rw [map_smul, act_pairsElt, pairsElt_append, smul_mul_smul_comm]
    · rw [map_zero, mul_zero]

/-- **The powers of `Q`**: `Q ^ m` is `m!` times the sum over the choices of `m` crossings. -/
theorem tensorQ_pow (w : BraidWord (n + 1)) (m : ℕ) :
    tensorQ w ^ m = m.factorial • choiceSum w m := by
  induction w generalizing m with
  | nil =>
    cases m with
    | zero => simp [choiceSum, choices, pairsElt]
    | succ m => simp [choiceSum, choices, tensorQ]
  | cons l w ih =>
    have hs : ((l.2 : ℤ) • pairsElt (cutPairs l.1)) * ((l.2 : ℤ) • pairsElt (cutPairs l.1)) = 0 := by
      rw [smul_mul_smul_comm, cut_sq, smul_zero]
    cases m with
    | zero =>
      have := ih 0
      rw [choiceSum_cons_zero, ← map_nsmul, ← this]; simp
    | succ m =>
      rw [tensorQ, add_pow_of_sq_zero ((commute_cut _ _).smul_left _) hs, ← map_pow, ← map_pow, ih, ih,
        choiceSum_cons_succ, smul_add, map_nsmul, map_nsmul, mul_smul_comm, smul_smul,
        Nat.factorial_succ]

end JonesFitting
