import JonesFitting.TensorQ
import JonesFitting.Split
import JonesFitting.Coefficients

/-!
# The Jones polynomial as an explicit sum over choices of crossings

Over `ℤ⟦x⟧`, `t = x - 1`. For every choice of crossings there is one determinant. The sum of these
determinants with explicit coefficients is `closedSeries w`; it is the Jones polynomial up to a sign
and a power of `t ^ (1/4)` (`eval_jones_eq`).
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory PowerSeries

namespace JonesFitting

variable {n : ℕ}

/-! ### One crossing, over any ring -/

section crossing

variable {R : Type*} [CommRing R] (a s : Rˣ)

/-- Conjugation by the diagonal matrix with the entries `s ^ l`. -/
def conjS (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (diagonal fun l : Fin n => ((s ^ (l : ℕ) : Rˣ) : R)) * X * diagonal fun l : Fin n => ((s⁻¹ ^ (l : ℕ) : Rˣ) : R)

theorem conjS_inv_mul : (diagonal fun l : Fin n => ((s⁻¹ ^ (l : ℕ) : Rˣ) : R)) *
    (diagonal fun l : Fin n => ((s ^ (l : ℕ) : Rˣ) : R)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext l
  rw [← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]

theorem conjS_mul_inv : (diagonal fun l : Fin n => ((s ^ (l : ℕ) : Rˣ) : R)) *
    (diagonal fun l : Fin n => ((s⁻¹ ^ (l : ℕ) : Rˣ) : R)) = 1 := mul_eq_one_comm.1 (conjS_inv_mul s)

theorem conjS_mul (X Y : Matrix (Fin n) (Fin n) R) : conjS s (X * Y) = conjS s X * conjS s Y := by
  calc conjS s (X * Y) = (diagonal fun l : Fin n => ((s ^ (l : ℕ) : Rˣ) : R)) * X * 1 * Y *
        diagonal fun l : Fin n => ((s⁻¹ ^ (l : ℕ) : Rˣ) : R) := by simp [conjS, Matrix.mul_assoc]
    _ = _ := by rw [← conjS_inv_mul s]; simp only [conjS, Matrix.mul_assoc]

theorem conjS_one : conjS s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [conjS, Matrix.mul_one, conjS_mul_inv]

theorem det_conjS (y : Fin n → R) (X : Matrix (Fin n) (Fin n) R) :
    (1 + diagonal y * conjS s X).det = (1 + diagonal y * X).det := by
  have h : 1 + diagonal y * conjS s X = conjS s (1 + diagonal y * X) := by
    have h1 : conjS s (diagonal y) = diagonal y := by
      rw [conjS, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext l
      rw [mul_right_comm, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, one_mul]
    have h2 : conjS s (1 + diagonal y * X) = conjS s 1 + conjS s (diagonal y * X) := by
      simp only [conjS, Matrix.mul_add, Matrix.add_mul]
    rw [h2, conjS_one, conjS_mul, h1]
  rw [h, conjS, det_mul, det_mul, mul_right_comm, ← det_mul, conjS_mul_inv, det_one, one_mul]

theorem conjS_blk {j k : Fin n} (h : (k : ℕ) = j + 1) (p p' r r' : R) :
    conjS s (blk j k p p' r r') = blk j k p (((s⁻¹ : Rˣ) : R) * p') ((s : R) * r) r' := by
  have hjk : j ≠ k := by rintro rfl; omega
  have hu : ∀ m : ℕ, ((s ^ m : Rˣ) : R) * ((s⁻¹ ^ m : Rˣ) : R) = 1 := fun m => by
    rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have hs : ∀ (z : Rˣ) (m : ℕ), ((z ^ (m + 1) : Rˣ) : R) = ((z ^ m : Rˣ) : R) * z := fun z m => by
    rw [pow_succ, Units.val_mul]
  ext b c
  rw [conjS, mul_diagonal, diagonal_mul]
  simp only [blk, of_apply]
  by_cases hc : c = j
  · subst hc
    by_cases hb : b = c
    · subst hb; simp only [ite_true]; linear_combination p * hu b
    · by_cases hb' : b = k
      · subst hb'
        simp only [ite_true, hb, ite_false, h, hs s]
        linear_combination (s : R) * r * hu c
      · simp [hb, hb']
  · by_cases hc' : c = k
    · subst hc'
      by_cases hb : b = j
      · subst hb
        simp only [ite_true, hc, ite_false, h, hs s⁻¹]
        linear_combination ((s⁻¹ : Rˣ) : R) * p' * hu b
      · by_cases hb' : b = c
        · subst hb'; simp only [ite_true, hb, ite_false]; linear_combination r' * hu b
        · simp [hb, hb', hc]
    · by_cases hb : b = c
      · subst hb; simp only [ite_true, hc, hc', ite_false]; linear_combination hu b
      · simp [hb, hc, hc']

theorem positive_eq {j k : Fin n} (h : (k : ℕ) = j + 1) :
    (a : R) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) +
      ((a⁻¹ : Rˣ) : R) • spinGenerator (a ^ 2) j k =
    (a : R) • (-(((a⁻¹ ^ 4 : Rˣ) : R)) • lam (conjS (-a ^ 2) (blk j k (1 - ((a ^ 4 : Rˣ) : R)) ((a ^ 4 : Rˣ) : R)
        1 0)) + xOf a • lam (conjS (-a ^ 2) (blk j k 0 0 0 0))) := by
  set b : R := ((a⁻¹ : Rˣ) : R) with hb
  have hab : (a : R) * b = 1 := a.mul_inv
  have hb4 : ((a⁻¹ ^ 4 : Rˣ) : R) = b ^ 4 := by simp [hb]
  have ha4 : ((a ^ 4 : Rˣ) : R) = (a : R) ^ 4 := by simp
  have hx : xOf a = 1 + b ^ 4 := by simp [xOf, hb]
  have hq : ((a ^ 2 : Rˣ) : R) = (a : R) ^ 2 := by simp
  have hq' : (((a ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = b ^ 2 := by rw [← inv_pow]; simp [hb]
  have hs : ((a⁻¹ ^ 2 : Rˣ) : R) = b ^ 2 := by simp [hb]
  have h4 : (a : R) ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, hab, one_pow]
  have h2 : (a : R) ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have key := one_add_smul_spinGenerator (a ^ 2) h (b ^ 2) (-b ^ 4) (1 - (a : R) ^ 4) (-(a : R) ^ 2)
    (-(a : R) ^ 2) 0 (by rw [hq']; linear_combination h4)
    (by linear_combination b ^ 2 * h2) (by linear_combination b ^ 2 * h2)
    (by rw [hq]; linear_combination h2) (by linear_combination h4)
  have e1 : (a : R) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) + b • spinGenerator (a ^ 2) j k =
      (a : R) • (1 + b ^ 2 • spinGenerator (a ^ 2) j k) := by
    rw [smul_add, smul_smul]; congr 2; linear_combination -b * hab
  have e2 : blk j k (1 - (a : R) ^ 4) (-b ^ 2 * (a : R) ^ 4) (-(a : R) ^ 2 * 1) 0 =
      blk j k (1 - (a : R) ^ 4) (-(a : R) ^ 2) (-(a : R) ^ 2) 0 := by
    congr 1
    · linear_combination -(a : R) ^ 2 * h2
    · ring
  have hs1 : ((-a ^ 2 : Rˣ) : R) = -(a : R) ^ 2 := by simp
  have hs2 : (((-a ^ 2)⁻¹ : Rˣ) : R) = -b ^ 2 := by rw [inv_neg, Units.val_neg, hq']
  rw [e1, key, conjS_blk _ h, conjS_blk _ h, hx, hs1, hs2, hb4, ha4, e2]
  simp only [mul_zero]
  congr 3; ring

theorem negative_eq {j k : Fin n} (h : (k : ℕ) = j + 1) :
    ((a⁻¹ : Rˣ) : R) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) +
      (a : R) • spinGenerator (a ^ 2) j k =
    ((a⁻¹ : Rˣ) : R) • (-(((a ^ 4 : Rˣ) : R)) • lam (conjS (-a ^ 2) (blk j k 0 1
        ((a⁻¹ ^ 4 : Rˣ) : R) (1 - ((a⁻¹ ^ 4 : Rˣ) : R)))) +
      (((a ^ 4 : Rˣ) : R) * xOf a) • lam (conjS (-a ^ 2) (blk j k 0 0 0 0))) := by
  set b : R := ((a⁻¹ : Rˣ) : R) with hb
  have hab : (a : R) * b = 1 := a.mul_inv
  have ha4 : ((a ^ 4 : Rˣ) : R) = (a : R) ^ 4 := by simp
  have hx : xOf a = 1 + b ^ 4 := by simp [xOf, hb]
  have hq : ((a ^ 2 : Rˣ) : R) = (a : R) ^ 2 := by simp
  have hq' : (((a ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = b ^ 2 := by rw [← inv_pow]; simp [hb]
  have hs : ((a⁻¹ ^ 2 : Rˣ) : R) = b ^ 2 := by simp [hb]
  have h4 : (a : R) ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, hab, one_pow]
  have h2 : (a : R) ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have key := one_add_smul_spinGenerator (a ^ 2) h ((a : R) ^ 2) (-(a : R) ^ 4) 0 (-b ^ 2)
    (-b ^ 2) (1 - b ^ 4) (by rw [hq']; linear_combination h2)
    (by linear_combination (a : R) ^ 2 * h2) (by linear_combination (a : R) ^ 2 * h2)
    (by rw [hq]; linear_combination h4) (by linear_combination h4)
  have e1 : b • (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) + (a : R) • spinGenerator (a ^ 2) j k =
      b • (1 + (a : R) ^ 2 • spinGenerator (a ^ 2) j k) := by
    rw [smul_add, smul_smul]; congr 2; linear_combination -(a : R) * hab
  have hb4 : ((a⁻¹ ^ 4 : Rˣ) : R) = b ^ 4 := by simp [hb]
  have e2 : blk j k 0 (-b ^ 2 * 1) (-(a : R) ^ 2 * b ^ 4) (1 - b ^ 4) =
      blk j k 0 (-b ^ 2) (-b ^ 2) (1 - b ^ 4) := by
    congr 1
    · ring
    · linear_combination (-b ^ 2) * h2
  have hs1 : ((-a ^ 2 : Rˣ) : R) = -(a : R) ^ 2 := by simp
  have hs2 : (((-a ^ 2)⁻¹ : Rˣ) : R) = -b ^ 2 := by rw [inv_neg, Units.val_neg, hq']
  rw [e1, key, conjS_blk _ h, conjS_blk _ h, hx, hs1, hs2, ha4, hb4, e2]
  simp only [mul_zero]
  congr 3; linear_combination -h4

end crossing

/-! ### The terms over `ℤ⟦x⟧` -/

/-- The inverse of `t` in `ℤ⟦x⟧`. -/
noncomputable def tInv : ℤ⟦X⟧ := ((isUnit_tS.unit⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)

theorem tS_mul_tInv : tS * tInv = 1 := by
  have := isUnit_tS.unit.mul_inv; rwa [IsUnit.unit_spec] at this

theorem neg_tInv : -tInv = 1 + X * -tInv := by
  have h := tS_mul_tInv; rw [tS] at h; linear_combination h

/-- An integer matrix read over `ℤ⟦x⟧`. -/
noncomputable abbrev toS {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ⟦X⟧ :=
  toR ℤ⟦X⟧ B

/-- One term of the expansion: a coefficient `c`, a matrix `Z`, and the choice of crossings that it
belongs to, with its sign `s` and its list of pairs `L`. -/
structure Term (n : ℕ) where
  c : ℤ⟦X⟧
  Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧
  s : ℤ
  L : List (Pair (n + 1))

/-- The Burau matrix of a letter over `ℤ⟦x⟧`, with `t = x - 1` (up to conjugation). For a positive letter it is
`1 - 1/t, 1/t; 1, 0`, for a negative letter `0, 1; t, 1 - t`. -/
noncomputable def serMat (l : Fin (n + 1 - 1) × ℤˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧ :=
  if l.2 = 1 then blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1)
    (1 - tInv) tInv 1 0
  else blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) 0 1 tS (1 - tS)

/-- The coefficient of the term in which a crossing is not chosen. -/
noncomputable def keepCoeff (l : Fin (n + 1 - 1) × ℤˣ) : ℤ⟦X⟧ := if l.2 = 1 then -tS else -tInv

/-- The coefficient of the term in which a crossing is chosen. -/
noncomputable def cutCoeff (l : Fin (n + 1 - 1) × ℤˣ) : ℤ⟦X⟧ := if l.2 = 1 then X else tInv * X

noncomputable def keepTerm (l : Fin (n + 1 - 1) × ℤˣ) (t : Term n) : Term n :=
  ⟨keepCoeff l * t.c, serMat l * t.Z, t.s, t.L.map (actPair l)⟩

noncomputable def cutTerm (l : Fin (n + 1 - 1) × ℤˣ) (t : Term n) : Term n :=
  ⟨cutCoeff l * t.c, blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) 0 0 0 0 * t.Z,
    (l.2 : ℤ) * t.s, cutPairs l.1 ++ t.L.map (actPair l)⟩

/-- All terms of a braid word, one for each choice of crossings. -/
noncomputable def allTerms : BraidWord (n + 1) → List (Term n)
  | [] => [⟨1, 1, 1, []⟩]
  | l :: w => (allTerms w).map (keepTerm l) ++ (allTerms w).map (cutTerm l)

theorem choices_eq (w : BraidWord (n + 1)) :
    choices w = (allTerms w).map fun t => (t.s, t.L) := by
  induction w with
  | nil => simp [choices, allTerms]
  | cons l w ih =>
    rw [choices, allTerms, ih, List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    rfl

/-! ### What a term looks like modulo `x` -/

theorem blk_diff {j k : Fin n} (p p' r r' y y' z z' : ℤ⟦X⟧) :
    ∃ Y, blk j k (p + X * y) (p' + X * y') (r + X * z) (r' + X * z') = blk j k p p' r r' +
      (X : ℤ⟦X⟧) • Y := by
  refine ⟨Matrix.of fun b c => if c = j then (if b = j then y else if b = k then z else 0)
      else if c = k then (if b = j then y' else if b = k then z' else 0) else 0, ?_⟩
  ext1 b c
  simp only [blk, Matrix.add_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem toS_blk {j k : Fin n} (p p' r r' : ℤ) : toS (blk j k p p' r r') =
    blk j k (p : ℤ⟦X⟧) (p' : ℤ⟦X⟧) (r : ℤ⟦X⟧) (r' : ℤ⟦X⟧) := by
  ext1 b c
  simp only [toR, blk, map_apply, of_apply]
  split_ifs <;> simp

theorem toS_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) : toS (A * B) = toS A * toS B :=
  Matrix.map_mul

/-- The derivative of `serMat l` at `x = 0`, multiplied from the right by the inverse of
`letterMat l`. -/
def derMat (l : Fin (n + 1 - 1) × ℤˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  if l.2 = 1 then vecMulVec (Pi.single (BraidGroup.strand l.1) 1)
    (Pi.single (BraidGroup.strand l.1) 1 - Pi.single (BraidGroup.strandSucc l.1) 1)
  else vecMulVec (Pi.single (BraidGroup.strandSucc l.1) 1)
    (Pi.single (BraidGroup.strand l.1) 1 - Pi.single (BraidGroup.strandSucc l.1) 1)

theorem const_tInv : constantCoeff tInv = -1 := by
  have h := congrArg constantCoeff neg_tInv
  simp only [map_neg, map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero] at h
  omega

theorem serMat_eq (l : Fin (n + 1 - 1) × ℤˣ) :
    ∃ Y, serMat l = toS (letterMat l) + (X : ℤ⟦X⟧) • Y ∧
      Y.map constantCoeff = derMat l * letterMat l := by
  obtain ⟨i, ε⟩ := l
  have h := BraidGroup.strand_ne_strandSucc i
  have hne : ¬((-1 : ℤˣ) = 1) := by decide
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨Matrix.of fun b c => if b = BraidGroup.strand i then
      (if c = BraidGroup.strand i then -tInv else if c = BraidGroup.strandSucc i then tInv else 0)
      else 0, ?_, ?_⟩
    · rw [letterMat_one, toS_blk]
      ext1 b c
      simp only [serMat, blk, Matrix.add_apply, of_apply, Matrix.smul_apply, smul_eq_mul, ite_true]
      push_cast
      split_ifs <;> simp_all
      all_goals first | linear_combination neg_tInv | linear_combination -neg_tInv
    · rw [letterMat_one]
      ext1 b c
      simp only [derMat, ite_true, vecMulVec_mul, sub_vecMul, single_one_vecMul, vecMulVec_apply,
        map_apply, of_apply, Pi.sub_apply, Matrix.row, blk]
      split_ifs <;> simp_all [const_tInv]
  · refine ⟨Matrix.of fun b c => if b = BraidGroup.strandSucc i then
      (if c = BraidGroup.strand i then 1 else if c = BraidGroup.strandSucc i then -1 else 0)
      else 0, ?_, ?_⟩
    · rw [letterMat_neg_one, toS_blk]
      ext1 b c
      simp only [serMat, blk, Matrix.add_apply, of_apply, Matrix.smul_apply, smul_eq_mul, tS]
      push_cast
      split_ifs <;> simp_all
      all_goals ring
    · rw [letterMat_neg_one]
      ext1 b c
      simp only [derMat, hne, ite_false, vecMulVec_mul, sub_vecMul, single_one_vecMul, vecMulVec_apply,
        map_apply, of_apply, Pi.sub_apply, Matrix.row, blk]
      split_ifs <;> simp_all

/-- `1 - e_j e*_j` as a block matrix, and the product of the two for `j, k`. -/
theorem prodOne_cut (i : Fin (n + 1 - 1)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    prodOne (cutPairs i) * M = of fun a b =>
      if a = BraidGroup.strand i ∨ a = BraidGroup.strandSucc i then 0 else M a b := by
  have h := BraidGroup.strand_ne_strandSucc i
  simp only [prodOne, cutPairs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  generalize BraidGroup.strand i = j at *
  generalize BraidGroup.strandSucc i = k at *
  have h1 : ∀ (l : Fin (n + 1)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (a b),
      ((1 - vecMulVec (Pi.single l 1) (Pi.single l 1)) * M :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) a b = if a = l then 0 else M a b := by
    intro l M a b
    rw [sub_mul, one_mul, vecMulVec_mul, Matrix.sub_apply, vecMulVec_apply, single_one_vecMul]
    by_cases ha : a = l
    · subst ha; simp
    · simp [ha]
  ext1 a b
  rw [Matrix.mul_assoc, h1, h1, of_apply]
  split_ifs <;> simp_all

theorem blk_zero_eq (l : Fin (n + 1 - 1) × ℤˣ) :
    blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) (0 : ℤ) 0 0 0 =
      prodOne (cutPairs l.1) * letterMat l := by
  have h := BraidGroup.strand_ne_strandSucc l.1
  rw [prodOne_cut]
  ext1 a b
  simp only [letterMat, blk, of_apply]
  split_ifs <;> simp_all

theorem prodOne_append (L L' : List (Pair (n + 1))) :
    prodOne (L ++ L') = prodOne L * prodOne L' := by simp [prodOne]

theorem letterMat_mul_prodOne (l : Fin (n + 1 - 1) × ℤˣ) (L : List (Pair (n + 1))) :
    letterMat l * prodOne L = prodOne (L.map (actPair l)) * letterMat l := by
  induction L with
  | nil => simp [prodOne]
  | cons p L ih =>
    have h1 : ∀ (q : Pair (n + 1)) L', prodOne (q :: L') = (1 - vecMulVec q.1 q.2) * prodOne L' :=
      fun q L' => by simp [prodOne]
    have h2 : letterMat l * (1 - vecMulVec p.1 p.2) =
        (1 - vecMulVec (actPair l p).1 (actPair l p).2) * letterMat l := by
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_vecMulVec, vecMulVec_mul, actPair, vecMul_vecMul,
        letterInv_mul, vecMul_one]
    rw [List.map_cons, h1, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

/-- The shape of a term with `m` chosen crossings. -/
def Good (w : BraidWord (n + 1)) (t : Term n) : Prop :=
  ∃ (m : ℕ) (u : ℤ⟦X⟧) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧), t.L.length = 2 * m ∧
    t.c = PowerSeries.C t.s * X ^ m * (1 + X * u) ∧
    t.Z = toS (prodOne t.L * burauInt w) + (X : ℤ⟦X⟧) • Y

theorem allTerms_good (w : BraidWord (n + 1)) : ∀ t ∈ allTerms w, Good w t := by
  induction w with
  | nil =>
    intro t ht
    rw [allTerms, List.mem_singleton] at ht
    subst ht
    refine ⟨0, 0, 0, rfl, by simp, ?_⟩
    have hB : burauInt ([] : List _) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := burauInt_nil
    rw [hB]; simp [prodOne, toR]
  | cons l w ih =>
    intro t ht
    rw [allTerms, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> obtain ⟨m, u, Y, h1, h2, h3⟩ := ih t ht
    · obtain ⟨Y', hY', -⟩ := serMat_eq l
      obtain ⟨u', hu'⟩ : ∃ u', keepCoeff l = 1 + X * u' := by
        rw [keepCoeff]; split_ifs
        · exact ⟨-1, by rw [tS]; ring⟩
        · exact ⟨_, neg_tInv⟩
      refine ⟨m, u + u' * (1 + X * u), toS (letterMat l) * Y + Y' * t.Z, by simpa [keepTerm] using h1,
        ?_, ?_⟩
      · simp only [keepTerm]; rw [h2, hu']; ring
      · simp only [keepTerm]
        rw [burauInt_cons, ← Matrix.mul_assoc, ← letterMat_mul_prodOne, Matrix.mul_assoc, toS_mul, hY',
          add_mul]
        conv_lhs => enter [1]; rw [h3]
        rw [mul_add, smul_mul_assoc, mul_smul_comm, smul_add, add_assoc]
    · obtain ⟨u', hu'⟩ : ∃ u', cutCoeff l = PowerSeries.C (l.2 : ℤ) * X * (1 + X * u') := by
        obtain ⟨i, ε⟩ := l
        rcases Int.units_eq_one_or ε with rfl | rfl
        · exact ⟨0, by simp [cutCoeff]⟩
        · refine ⟨-tInv, ?_⟩
          rw [← neg_tInv]; simp [cutCoeff, mul_comm]
      refine ⟨m + 1, u + u' * (1 + X * u),
        toS (blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) 0 0 0 0) * Y, ?_, ?_, ?_⟩
      · simp [cutTerm, cutPairs, h1]; ring
      · simp only [cutTerm]; rw [h2, hu', map_mul]; ring
      · simp only [cutTerm]
        rw [burauInt_cons, prodOne_append, Matrix.mul_assoc, ← Matrix.mul_assoc _ (letterMat l),
          ← letterMat_mul_prodOne, Matrix.mul_assoc (letterMat l), ← Matrix.mul_assoc _ (letterMat l),
          ← blk_zero_eq, toS_mul, ← mul_smul_comm, ← mul_add, ← h3, toS_blk]
        simp

/-! ### The sum of the terms is the Jones polynomial -/

/-- The weights of the strands: the first strand is left open. -/
noncomputable def ratioS (n : ℕ) (l : Fin (n + 1)) : ℤ⟦X⟧ := if l = 0 then 0 else tS

/-- The determinant of a term. -/
noncomputable def Term.value (t : Term n) : ℤ⟦X⟧ := t.c * (1 + diagonal (ratioS n) * t.Z).det

/-- The sum of all terms: a power series in `x` that is the Jones polynomial of the closure up to a
unit. -/
noncomputable def closedSeries (w : BraidWord (n + 1)) : ℤ⟦X⟧ := ((allTerms w).map Term.value).sum

/-- `ℤ⟦x⟧ → BigRing`. -/
noncomputable abbrev φ : ℤ⟦X⟧ →+* BigRing := algebraMap ℤ⟦X⟧ BigRing

theorem φ_tInv : φ tInv = ((aBig ^ 4 : BigRingˣ) : BigRing) := by
  have h1 : ((aBig ^ 4 : BigRingˣ) : BigRing) * ((aBig⁻¹ ^ 4 : BigRingˣ) : BigRing) = 1 := by
    rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have h2 : φ tS * φ tInv = 1 := by rw [← map_mul, tS_mul_tInv, map_one]
  rw [aBig_inv_pow_four] at h1
  calc φ tInv = (((aBig ^ 4 : BigRingˣ) : BigRing) * φ tS) * φ tInv := by rw [h1, one_mul]
    _ = _ := by rw [mul_assoc, h2, mul_one]

theorem map_blk {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (j k : Fin m)
    (p p' r r' : R) : (blk j k p p' r r').map f = blk j k (f p) (f p') (f r) (f r') := by
  ext1 b c
  simp only [blk, map_apply, of_apply]
  split_ifs <;> simp

/-- The operator on spin states that belongs to a term. -/
noncomputable def Term.op (t : Term n) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) BigRing :=
  φ t.c • lam (conjS (-aBig ^ 2) (t.Z.map φ))

theorem op_mul (c : ℤ⟦X⟧) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧) (t : Term n) (s L) :
    (φ c • lam (conjS (-aBig ^ 2) (A.map φ))) * t.op = Term.op ⟨c * t.c, A * t.Z, s, L⟩ := by
  simp only [Term.op]
  rw [smul_mul_smul_comm, ← lam_mul, ← conjS_mul, map_mul, Matrix.map_mul]

/-- The unit of a letter. -/
noncomputable def letterUnit (l : Fin (n + 1 - 1) × ℤˣ) : BigRingˣ := aBig ^ (l.2 : ℤ)

theorem letter_eq (l : Fin (n + 1 - 1) × ℤˣ) :
    spinRep (aBig ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq aBig)
      (jones (n + 1) aBig (BraidGroup.sigma l.1 ^ (l.2 : ℤ)) :
        TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) =
      (letterUnit l : BigRing) • (φ (keepCoeff l) • lam (conjS (-aBig ^ 2) ((serMat l).map φ)) +
        φ (cutCoeff l) • lam (conjS (-aBig ^ 2) ((blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1)
          (0 : ℤ⟦X⟧) 0 0 0).map φ))) := by
  obtain ⟨i, ε⟩ := l
  have hsp : spinRep (aBig ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq aBig)
      (e (jonesDelta aBig) i : TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) =
      spinGenerator (aBig ^ 2) (BraidGroup.strand i) (BraidGroup.strandSucc i) := spinRep_e _ _ _
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one, jones_sigma, jonesUnit_val, crossing_def, map_add, map_smul,
      map_smul, map_one, hsp, positive_eq aBig (strandSucc_val i), xOf_aBig, aBig_inv_pow_four, ← φ_tInv]
    simp [letterUnit, keepCoeff, cutCoeff, serMat, map_blk]
  · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv, jones_sigma,
      jonesUnit_inv_val, crossing_def, map_add, map_smul, map_smul, map_one, hsp,
      negative_eq aBig (strandSucc_val i), xOf_aBig, aBig_inv_pow_four, ← φ_tInv]
    simp [letterUnit, keepCoeff, cutCoeff, serMat, map_blk]

theorem spin_eq (w : BraidWord (n + 1)) : ∃ u ∈ Subgroup.closure {(-1 : BigRingˣ), aBig},
    spinRep (aBig ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq aBig)
      (jones (n + 1) aBig w.toBraid : TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) =
      (u : BigRing) • ((allTerms w).map Term.op).sum := by
  induction w with
  | nil =>
    refine ⟨1, one_mem _, ?_⟩
    rw [BraidWord.toBraid_nil, map_one, Units.val_one, map_one]
    simp [allTerms, Term.op, conjS_one, lam_one]
  | cons l w ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨letterUnit l * u, mul_mem (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _) hu, ?_⟩
    rw [BraidWord.toBraid_cons, map_mul, Units.val_mul, map_mul, h, letter_eq, smul_mul_smul_comm,
      Units.val_mul]
    congr 1
    rw [add_mul, ← List.sum_map_mul_left, ← List.sum_map_mul_left, allTerms, List.map_append,
      List.sum_append, List.map_map, List.map_map]
    congr 2
    · exact List.map_congr_left fun t _ => op_mul _ _ _ _ _
    · exact List.map_congr_left fun t _ => op_mul _ _ _ _ _

theorem openTrace_op (t : Term n) :
    openTrace (aBig ^ 2) t.op = (-((aBig ^ 2 : BigRingˣ) : BigRing)) ^ (n + 1) * φ t.value := by
  have h1 : diagonal (ratio aBig n) = (diagonal (ratioS n)).map φ := by
    rw [diagonal_map (map_zero _)]
    congr 1; funext l
    simp only [ratio, ratioS, aBig_inv_pow_four]
    split_ifs <;> simp
  have h2 : 1 + diagonal (ratio aBig n) * t.Z.map φ = φ.mapMatrix (1 + diagonal (ratioS n) * t.Z) := by
    rw [h1, map_add, map_one, map_mul]; rfl
  rw [Term.op, openTrace_smul, openTrace_lam, det_conjS, h2, ← RingHom.map_det, Term.value, map_mul]
  ring

theorem openTrace_sum (L : List (Term n)) :
    openTrace (aBig ^ 2) (L.map Term.op).sum =
      (-((aBig ^ 2 : BigRingˣ) : BigRing)) ^ (n + 1) * φ (L.map Term.value).sum := by
  induction L with
  | nil => simp [openTrace]
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, openTrace_add, ih, openTrace_op, List.map_cons, List.sum_cons,
      map_add, mul_add]

/-- **The Jones polynomial of a closed braid is `closedSeries w`**, up to a sign and a power of
`t ^ (1/4)`. -/
theorem eval_jones_eq (w : BraidWord (n + 1)) : ∃ u ∈ Subgroup.closure {(-1 : BigRingˣ), aBig},
    LaurentPolynomial.eval₂ (Int.castRingHom BigRing) (aBig⁻¹ ^ 2) w.closure.jonesPolynomial =
      (u : BigRing) * φ (closedSeries w) := by
  have h1 := BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial aBig w
  rw [MarkovBraid.jonesTrace_def] at h1
  have h2 := neg_q_mul_markovTrace (aBig ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq aBig) n
    (jones (n + 1) aBig w.toBraid)
  obtain ⟨u, hu, h3⟩ := spin_eq w
  rw [h3, openTrace_smul, openTrace_sum, ← closedSeries] at h2
  set V := LaurentPolynomial.eval₂ (Int.castRingHom BigRing) (aBig⁻¹ ^ 2) w.closure.jonesPolynomial
  set U := (-aBig ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ w.toBraid))
  have hA : aBig ∈ Subgroup.closure {(-1 : BigRingˣ), aBig} := Subgroup.subset_closure (by simp)
  have hM : (-1 : BigRingˣ) ∈ Subgroup.closure {(-1 : BigRingˣ), aBig} :=
    Subgroup.subset_closure (by simp)
  have hN : ∀ v ∈ Subgroup.closure {(-1 : BigRingˣ), aBig},
      -v ∈ Subgroup.closure {(-1 : BigRingˣ), aBig} := fun v hv => by
    rw [show -v = -1 * v by simp]; exact mul_mem hM hv
  refine ⟨-(aBig ^ 2)⁻¹ * (U * (u * (-aBig ^ 2) ^ (n + 1))), ?_, ?_⟩
  · refine mul_mem (hN _ (inv_mem (pow_mem hA _))) (mul_mem ?_ (mul_mem hu ?_))
    · exact Subgroup.zpow_mem _ (hN _ (pow_mem hA _)) _
    · exact pow_mem (hN _ (pow_mem hA _)) _
  have h4 : -((aBig ^ 2 : BigRingˣ) : BigRing) * V = (U : BigRing) * ((u : BigRing) *
      ((-((aBig ^ 2 : BigRingˣ) : BigRing)) ^ (n + 1) * φ (closedSeries w))) := by
    apply jonesDelta_regular
    change jonesDelta aBig * _ = jonesDelta aBig * _
    rw [mul_left_comm, ← h1, mul_left_comm, h2, mul_left_comm]
  have h5 : V = -(((aBig ^ 2)⁻¹ : BigRingˣ) : BigRing) * (-((aBig ^ 2 : BigRingˣ) : BigRing) * V) := by
    have e : -(((aBig ^ 2)⁻¹ : BigRingˣ) : BigRing) * (-((aBig ^ 2 : BigRingˣ) : BigRing) * V) =
        (((aBig ^ 2)⁻¹ : BigRingˣ) : BigRing) * ((aBig ^ 2 : BigRingˣ) : BigRing) * V := by ring
    rw [e, Units.inv_mul, one_mul]
  rw [h5, h4]
  simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
  ring

end JonesFitting
