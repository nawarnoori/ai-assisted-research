import JonesFitting.Odd

/-!
# The first coefficient of `closedSeries` for odd nullity

`closedSeries_odd` gives the coefficient of `x ^ (k + 1)` for `ν = 2 k + 1`, with the exact sign.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries

namespace JonesFitting

variable {n ν : ℕ}

/-- A letter of a braid word with its vectors `f_1, f_2` and forms `ψ_1, ψ_2`. -/
abbrev BLetter (n : ℕ) : Type := Letter (Fin (n + 1) → ℤ) (Fin (n + 1) → ℤ)

/-- The action of a letter of the braid on the vectors and forms of a later letter. -/
def actLetter (l : Fin (n + 1 - 1) × ℤˣ) (m : BLetter n) : BLetter n :=
  ⟨m.s, actPair l m.p, actPair l m.q⟩

/-- The two pairs of a first letter: `e_i e*_i` and `e_{i+1} e*_{i+1}`. -/
def firstLetter (l : Fin (n + 1 - 1) × ℤˣ) : BLetter n :=
  ⟨(l.2 : ℤ), (Pi.single (BraidGroup.strand l.1) 1, Pi.single (BraidGroup.strand l.1) 1),
    (Pi.single (BraidGroup.strandSucc l.1) 1, Pi.single (BraidGroup.strandSucc l.1) 1)⟩

/-- **The letters of a braid word**, `eq:letters` of the paper: the letter `m` has the sign `ε_m`, the
vectors `f_1 = g_m e_i`, `f_2 = g_m e_{i+1}` and the forms `ψ_1 = e*_i g_m⁻¹`, `ψ_2 = e*_{i+1} g_m⁻¹`. -/
def letters : BraidWord (n + 1) → List (BLetter n)
  | [] => []
  | l :: w => firstLetter l :: (letters w).map (actLetter l)

theorem flatL_map (l : Fin (n + 1 - 1) × ℤˣ) (S : List (BLetter n)) :
    flatL (S.map (actLetter l)) = (flatL S).map (actPair l) := by
  induction S with
  | nil => rfl
  | cons m S ih =>
    have h : ∀ (m : BLetter n) S, flatL (m :: S) = m.p :: m.q :: flatL S := fun m S => by simp [flatL]
    rw [List.map_cons, h, h, ih]; rfl

theorem SS_map {V W K : Type*} [CommRing K] (a : Letter V W → Letter V W) (ha : ∀ m, (a m).s = m.s)
    (Λ : List (Letter V W)) (k : ℕ) (φ : List (Letter V W) → K) :
    SS (Λ.map a) k φ = SS Λ k fun S => φ (S.map a) := by
  induction Λ generalizing k φ with
  | nil => cases k <;> rfl
  | cons m Λ ih =>
    cases k with
    | zero => simp only [List.map_cons, SS, ih]
    | succ k => simp only [List.map_cons, SS, ih, ha]

/-- The sum over the choices of `k` crossings of a word is the sum over the choices of `k` letters. -/
theorem choices_sum {K : Type*} [CommRing K] (w : BraidWord (n + 1)) (k : ℕ)
    (φ : List (Pair (n + 1)) → K) :
    ((choices w).map fun t => if t.2.length = 2 * k then (t.1 : K) * φ t.2 else 0).sum =
      SS (letters w) k fun S => φ (flatL S) := by
  induction w generalizing k φ with
  | nil =>
    cases k with
    | zero => simp [choices, letters, SS, flatL]
    | succ k => simp [choices, letters, SS]
  | cons l w ih =>
    rw [choices, List.map_append, List.sum_append, List.map_map, List.map_map, letters]
    have h1 : ((choices w).map ((fun t : ℤ × List (Pair (n + 1)) =>
        if t.2.length = 2 * k then (t.1 : K) * φ t.2 else 0) ∘
          fun t => (t.1, t.2.map (actPair l)))).sum =
        SS ((letters w).map (actLetter l)) k fun S => φ (flatL S) := by
      rw [SS_map (actLetter l) (fun _ => rfl)]
      simp only [flatL_map]
      rw [← ih k fun L => φ (L.map (actPair l))]
      simp [Function.comp_def]
    rw [h1]
    have hf : ∀ S : List (BLetter n), flatL (firstLetter l :: S) = cutPairs l.1 ++ flatL S :=
      fun S => by simp [flatL, firstLetter, cutPairs]
    cases k with
    | zero =>
      rw [SS]
      refine (add_eq_left (a := SS ((letters w).map (actLetter l)) 0 _)).2 ?_
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
      simp [cutPairs]
    | succ k =>
      rw [SS]
      congr 1
      rw [SS_map (actLetter l) (fun _ => rfl)]
      simp only [hf, flatL_map]
      rw [← ih k fun L => φ (cutPairs l.1 ++ L.map (actPair l)), ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      have hc : (cutPairs l.1 ++ t.2.map (actPair l)).length = 2 * (k + 1) ↔
          t.2.length = 2 * k := by simp [cutPairs]; omega
      simp only [Function.comp_apply, hc, firstLetter]
      split_ifs
      · push_cast; ring
      · rw [mul_zero]

/-! ### The first derivative of the terms -/

/-- The pair that is the derivative at `x = 0` of the matrix of a letter that is not chosen. -/
def derPair (m : BLetter n) : Pair (n + 1) :=
  if m.s = 1 then (m.p.1, m.p.2 - m.q.2) else (m.q.1, m.p.2 - m.q.2)

theorem derPair_act (l : Fin (n + 1 - 1) × ℤˣ) (m : BLetter n) :
    derPair (actLetter l m) = actPair l (derPair m) := by
  by_cases h : m.s = 1 <;> simp [derPair, actLetter, h, actPair, sub_vecMul]

theorem derMat_eq (l : Fin (n + 1 - 1) × ℤˣ) :
    derMat l = vecMulVec (derPair (firstLetter l)).1 (derPair (firstLetter l)).2 := by
  obtain ⟨i, ε⟩ := l
  have hne : ¬((-1 : ℤˣ) = 1) := by decide
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [derMat, derPair, firstLetter]
  · simp [derMat, derPair, firstLetter, hne]

theorem cut_mul_der (l : Fin (n + 1 - 1) × ℤˣ) :
    pairsElt (cutPairs l.1) * pairElt (derPair (firstLetter l)) = 0 := by
  have key : ∀ (f g ψ ψ' χ : Fin (n + 1) → ℤ),
      pairElt (f, ψ) * pairElt (g, χ) * pairElt (f, ψ') = 0 ∧
        pairElt (f, ψ) * pairElt (g, χ) * pairElt (g, ψ') = 0 := by
    intro f g ψ ψ' χ
    have h1 := fun f ψ ψ' => congrArg PairRing.val (cPair_same (n := n) f ψ ψ')
    simp only [map_mul, map_zero, val_cPair] at h1
    constructor
    · rw [mul_assoc, (commute_pairElt (g, χ) _).eq, ← mul_assoc]
      rw [h1, zero_mul]
    · rw [mul_assoc]
      rw [h1, mul_zero]
  have h1 : pairsElt (cutPairs l.1) = pairElt (firstLetter l).p * pairElt (firstLetter l).q := by
    simp [pairsElt, cutPairs, firstLetter]
  rw [h1]
  generalize firstLetter l = m
  obtain ⟨s, ⟨f, ψ⟩, ⟨g, χ⟩⟩ := m
  by_cases h : s = 1
  · rw [derPair, ite_eq_left h]; exact (key f g ψ (ψ - χ) χ).1
  · rw [derPair, ite_eq_right h]; exact (key f g ψ (ψ - χ) χ).2

/-- The first derivatives of all letters of a word. -/
noncomputable def derElt (w : BraidWord (n + 1)) : PairAlg (n + 1) :=
  ((letters w).map fun m => pairElt (derPair m)).sum

theorem derElt_cons (l : Fin (n + 1 - 1) × ℤˣ) (w : BraidWord (n + 1)) :
    derElt (l :: w : List _) = pairElt (derPair (firstLetter l)) + act l (derElt w) := by
  rw [derElt, letters, List.map_cons, List.sum_cons, derElt, map_list_sum, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun m _ => by
    simp only [Function.comp_apply, derPair_act, act_pairElt]

/-- The matrix of a term up to the first order: the coefficient of `x` is a sum over lists of pairs
with one pair more. -/
def FirstOrder (w : BraidWord (n + 1)) (t : Term n) : Prop :=
  ∃ (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧) (J : List (List (Pair (n + 1)))),
    t.Z = toS (prodOne t.L * burauInt w) + (X : ℤ⟦X⟧) • Y ∧
    Y.map constantCoeff = (J.map fun L' => (prodOne t.L - prodOne L') * burauInt w).sum ∧
    (∀ L' ∈ J, L'.length = t.L.length + 1 ∧
      ∃ u v, prodOne t.L - prodOne L' = vecMulVec u v) ∧
    (J.map pairsElt).sum = pairsElt t.L * derElt w

theorem map_const_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ⟦X⟧) :
    (A + B).map constantCoeff = A.map constantCoeff + B.map (constantCoeff (R := ℤ)) :=
  map_add (constantCoeff (R := ℤ)).mapMatrix A B

theorem map_const_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ⟦X⟧) :
    (A * B).map constantCoeff = A.map constantCoeff * B.map (constantCoeff (R := ℤ)) :=
  map_mul (constantCoeff (R := ℤ)).mapMatrix A B

theorem map_const_toS {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    (toS A).map (constantCoeff (R := ℤ)) = A := by
  have := const_toS A 0
  rwa [smul_zero, add_zero] at this

theorem conj_prodOne (l : Fin (n + 1 - 1) × ℤˣ) (L : List (Pair (n + 1))) :
    prodOne (L.map (actPair l)) = letterMat l * prodOne L * letterInv l := by
  have h : letterMat l * letterInv l = 1 := mul_eq_one_comm.1 (letterInv_mul l)
  rw [letterMat_mul_prodOne, Matrix.mul_assoc, h, Matrix.mul_one]

theorem allTerms_firstOrder (w : BraidWord (n + 1)) : ∀ t ∈ allTerms w, FirstOrder w t := by
  induction w with
  | nil =>
    intro t ht
    rw [allTerms, List.mem_singleton] at ht
    subst ht
    refine ⟨0, [], ?_, by ext a b; simp, by simp, by simp [derElt, letters]⟩
    have hB : burauInt ([] : List _) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := burauInt_nil
    rw [hB]; simp [prodOne, toR]
  | cons l w ih =>
    intro t ht
    rw [allTerms, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> obtain ⟨Y, J, h1, h2, h3, h4⟩ := ih t ht
    · obtain ⟨Y', hY', hY0⟩ := serMat_eq l
      have hZ0 : t.Z.map constantCoeff = prodOne t.L * burauInt w := by
        rw [h1]; exact const_toS _ _
      refine ⟨toS (letterMat l) * Y + Y' * t.Z,
        (derPair (firstLetter l) :: t.L.map (actPair l)) :: J.map (List.map (actPair l)), ?_, ?_, ?_, ?_⟩
      · simp only [keepTerm]
        rw [burauInt_cons, ← Matrix.mul_assoc, ← letterMat_mul_prodOne, Matrix.mul_assoc, toS_mul, hY',
          add_mul]
        conv_lhs => enter [1]; rw [h1]
        rw [mul_add, smul_mul_assoc, mul_smul_comm, smul_add, add_assoc]
      · rw [map_const_add, map_const_mul, map_const_mul, map_const_toS, hY0, hZ0, h2, List.map_cons,
          List.sum_cons, List.map_map, ← List.sum_map_mul_left]
        refine (add_comm _ _).trans ?_
        simp only [keepTerm]
        congr 1
        · have e1 : ∀ (q : Pair (n + 1)) L', prodOne (q :: L') =
            (1 - vecMulVec q.1 q.2) * prodOne L' := fun q L' => by simp [prodOne]
          have e2 : ∀ D Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, Z - (1 - D) * Z = D * Z :=
            fun D Z => by rw [sub_mul, one_mul, sub_sub_cancel]
          rw [e1, e2, ← derMat_eq, burauInt_cons, Matrix.mul_assoc, Matrix.mul_assoc,
            ← Matrix.mul_assoc (letterMat l), letterMat_mul_prodOne, Matrix.mul_assoc]
        · congr 1
          refine List.map_congr_left fun L' _ => ?_
          simp only [Function.comp_apply]
          rw [burauInt_cons, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_mul, ← letterMat_mul_prodOne,
            ← letterMat_mul_prodOne, mul_sub]
      · intro L' hL'
        rcases List.mem_cons.1 hL' with rfl | hL'
        · refine ⟨by simp [keepTerm], (derPair (firstLetter l)).1,
            (derPair (firstLetter l)).2 ᵥ* prodOne (t.L.map (actPair l)), ?_⟩
          have e1 : ∀ (q : Pair (n + 1)) L', prodOne (q :: L') =
            (1 - vecMulVec q.1 q.2) * prodOne L' := fun q L' => by simp [prodOne]
          simp only [keepTerm]
          rw [e1, sub_mul, one_mul, sub_sub_cancel, vecMulVec_mul]
        · obtain ⟨L'', hL'', rfl⟩ := List.mem_map.1 hL'
          obtain ⟨g1, u, v, g2⟩ := h3 L'' hL''
          refine ⟨by simpa [keepTerm] using g1, letterMat l *ᵥ u, v ᵥ* letterInv l, ?_⟩
          simp only [keepTerm]
          rw [conj_prodOne, conj_prodOne, ← sub_mul, ← mul_sub, g2, mul_vecMulVec, vecMulVec_mul]
      · simp only [keepTerm]
        rw [List.map_cons, List.sum_cons, List.map_map, derElt_cons, mul_add, ← act_pairsElt, ← map_mul,
          ← h4, map_list_sum, List.map_map]
        congr 1
        · rw [act_pairsElt, ← (commute_pairElt _ _).eq]; simp [pairsElt]
        · congr 1
          exact List.map_congr_left fun L' _ => (act_pairsElt l L').symm
    · refine ⟨toS (blk (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) 0 0 0 0) * Y,
        J.map fun L' => cutPairs l.1 ++ L'.map (actPair l), ?_, ?_, ?_, ?_⟩
      · simp only [cutTerm]
        rw [burauInt_cons, prodOne_append, Matrix.mul_assoc, ← Matrix.mul_assoc _ (letterMat l),
          ← letterMat_mul_prodOne, Matrix.mul_assoc (letterMat l), ← Matrix.mul_assoc _ (letterMat l),
          ← blk_zero_eq, toS_mul, ← mul_smul_comm, ← mul_add, ← h1, toS_blk]
        simp
      · rw [map_const_mul, map_const_toS, h2, List.map_map, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun L' _ => ?_
        simp only [Function.comp_apply, cutTerm]
        rw [prodOne_append, prodOne_append, ← mul_sub, burauInt_cons, blk_zero_eq]
        simp only [Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ (letterMat l), sub_mul, ← letterMat_mul_prodOne,
          ← letterMat_mul_prodOne, mul_sub]
      · intro L' hL'
        obtain ⟨L'', hL'', rfl⟩ := List.mem_map.1 hL'
        obtain ⟨g1, u, v, g2⟩ := h3 L'' hL''
        refine ⟨by simp [cutTerm, cutPairs, g1], prodOne (cutPairs l.1) *ᵥ (letterMat l *ᵥ u),
          v ᵥ* letterInv l, ?_⟩
        simp only [cutTerm]
        rw [prodOne_append, prodOne_append, ← mul_sub, conj_prodOne, conj_prodOne, ← sub_mul, ← mul_sub,
          g2, mul_vecMulVec, vecMulVec_mul, mul_vecMulVec]
      · simp only [cutTerm]
        rw [List.map_map, derElt_cons, pairsElt_append, mul_add, (commute_cut _ _).eq, mul_assoc,
          cut_mul_der, mul_zero, zero_add, ← (commute_cut _ _).eq, mul_assoc, ← act_pairsElt, ← map_mul,
          ← h4, map_list_sum, List.map_map, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun L' _ => ?_
        simp only [Function.comp_apply]
        rw [pairsElt_append, act_pairsElt]

/-- The element `Σ e_k e*_k`. -/
noncomputable def unitElt (n : ℕ) : PairAlg (n + 1) :=
  ∑ k : Fin (n + 1), pairElt ((Pi.single k 1, Pi.single k 1) : Pair (n + 1))

theorem coeff_one_term {w : BraidWord (n + 1)} {t : Term n} (ht : FirstOrder w t)
    (h0 : choiceDet w t.L = 0) :
    ∃ J : List (List (Pair (n + 1))), (∀ L' ∈ J, L'.length = t.L.length + 1) ∧
      (J.map pairsElt).sum = pairsElt t.L * derElt w ∧
      coeff 1 (1 + diagonal (ratioS n) * t.Z).det =
        ∑ k : Fin (n + 1), choiceDet w ((Pi.single k 1, Pi.single k 1) :: t.L) -
          (J.map (choiceDet w)).sum := by
  obtain ⟨Y, J, h1, h2, h3, h4⟩ := ht
  refine ⟨J, fun L' hL' => (h3 L' hL').1, h4, ?_⟩
  choose! u v huv using fun L' hL' => (h3 L' hL').2
  set P := prodOne t.L * burauInt w with hP
  set A : Matrix (Fin n) (Fin n) ℤ := 1 - P.submatrix Fin.succ Fin.succ with hA
  have hA0 : A.det = 0 := h0
  let J' : List ((Fin n → ℤ) × (Fin n → ℤ)) :=
    (List.finRange (n + 1)).map (fun k => (fun a => (Pi.single k 1 : Fin (n + 1) → ℤ) a.succ,
      fun b => P k b.succ)) ++
    J.map fun L' => (fun a => -u L' a.succ, fun b => (v L' ᵥ* burauInt w) b.succ)
  have hJ' : (J'.map fun p => vecMulVec p.1 p.2).sum =
      (P - Y.map constantCoeff).submatrix Fin.succ Fin.succ := by
    ext1 a b
    rw [List.map_append, List.sum_append, List.map_map, List.map_map, Matrix.add_apply, submatrix_apply,
      Matrix.sub_apply, h2, sub_eq_add_neg]
    congr 1
    · rw [← List.ofFn_eq_map, List.sum_ofFn, Matrix.sum_apply]
      simp [vecMulVec_apply, Pi.single_apply]
    · have e : ∀ (l : List (List (Pair (n + 1)))), (∀ L' ∈ l, L' ∈ J) →
          (l.map ((fun p : (Fin n → ℤ) × (Fin n → ℤ) => vecMulVec p.1 p.2) ∘ fun L' =>
            (fun a => -u L' a.succ, fun b => (v L' ᵥ* burauInt w) b.succ))).sum a b =
          -(l.map fun L' => (prodOne t.L - prodOne L') * burauInt w).sum a.succ b.succ := by
        intro l hl
        induction l with
        | nil => simp
        | cons L' l ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Matrix.add_apply,
            Matrix.add_apply, ih fun x hx => hl x (by simp [hx]), huv L' (hl L' (by simp)),
            vecMulVec_mul]
          simp only [Function.comp_apply, vecMulVec_apply]; ring
      exact e J fun _ h => h
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂ : Matrix (Fin n) (Fin n) ℤ⟦X⟧, (t.Z - Y).submatrix Fin.succ Fin.succ =
      toS ((P - Y.map constantCoeff).submatrix Fin.succ Fin.succ) + (X : ℤ⟦X⟧) • Y₂ := by
    have e1 : ∀ z : ℤ⟦X⟧, ∃ z', z = ((constantCoeff z : ℤ) : ℤ⟦X⟧) + X * z' := by
      intro z
      have : (X : ℤ⟦X⟧) ∣ z - ((constantCoeff z : ℤ) : ℤ⟦X⟧) := by
        rw [PowerSeries.X_dvd_iff, map_sub, map_intCast]; simp
      obtain ⟨z', hz'⟩ := this
      exact ⟨z', by rw [← hz']; ring⟩
    choose z' hz' using e1
    refine ⟨of fun a b => z' ((t.Z - Y) a.succ b.succ), ?_⟩
    ext1 a b
    have e2 : constantCoeff ((t.Z - Y) a.succ b.succ) =
        (P - Y.map constantCoeff) a.succ b.succ := by
      have e3 := congrFun (congrFun (const_toS P Y) a.succ) b.succ
      rw [Matrix.sub_apply, map_sub, h1, Matrix.sub_apply]
      exact congrArg (· - _) e3
    have e4 := hz' ((t.Z - Y) a.succ b.succ)
    rw [e2] at e4
    rw [submatrix_apply, e4]; simp [toR]
  have h5 : 1 + tS • t.Z.submatrix Fin.succ Fin.succ =
      (toS A + (X : ℤ⟦X⟧) • toS (J'.map fun p => vecMulVec p.1 p.2).sum) + (X : ℤ⟦X⟧) ^ 2 • Y₂ := by
    rw [value_split h1, hY₂, hJ', smul_add, smul_smul, ← pow_two, ← add_assoc]
  rw [det_open, coeff_one_det_congr h5, coeff_one_det, List.map_append, List.sum_append, List.map_map,
    List.map_map, sub_eq_add_neg]
  congr 1
  · rw [← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply]
    rw [hA0, sub_zero, choiceDet]
    congr 1
    have e1 : prodOne ((Pi.single k 1, Pi.single k 1) :: t.L) =
        (1 - vecMulVec (Pi.single k 1) (Pi.single k 1)) * prodOne t.L := by simp [prodOne]
    rw [e1, Matrix.mul_assoc, ← hP, sub_mul, one_mul, vecMulVec_mul, single_one_vecMul]
    ext1 a b
    simp only [hA, Matrix.add_apply, Matrix.sub_apply, submatrix_apply, vecMulVec_apply, Matrix.row]
    ring
  · have e : ∀ (l : List (List (Pair (n + 1)))), (∀ L' ∈ l, L' ∈ J) →
        (l.map ((fun p : (Fin n → ℤ) × (Fin n → ℤ) => (A + vecMulVec p.1 p.2).det - A.det) ∘ fun L' =>
          (fun a => -u L' a.succ, fun b => (v L' ᵥ* burauInt w) b.succ))).sum =
          -(l.map (choiceDet w)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons L' l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          ih fun x hx => hl x (by simp [hx])]
        simp only [Function.comp_apply]
        have g1 : A + vecMulVec (fun a => -u L' a.succ) (fun b => (v L' ᵥ* burauInt w) b.succ) =
            A + (-1 : ℤ) • vecMulVec (fun a => u L' a.succ)
              (fun b => (v L' ᵥ* burauInt w) b.succ) := by
          ext1 a b; simp [vecMulVec_apply]
        have g2 : A + vecMulVec (fun a => u L' a.succ) (fun b => (v L' ᵥ* burauInt w) b.succ) =
            1 - (prodOne L' * burauInt w).submatrix Fin.succ Fin.succ := by
          have g3 : prodOne L' * burauInt w = P - vecMulVec (u L') (v L' ᵥ* burauInt w) := by
            rw [← vecMulVec_mul, ← huv L' (hl L' (by simp)), sub_mul, ← hP, sub_sub_cancel]
          rw [g3]
          ext1 a b
          simp only [hA, Matrix.add_apply, Matrix.sub_apply, submatrix_apply, vecMulVec_apply]
          ring
        rw [g1, det_add_smul_vecMulVec, hA0, g2, ← choiceDet]; ring
    exact e J fun _ h => h

end JonesFitting
