import JonesFitting.Slice
import JonesFitting.Supersphere

/-!
# Colourings by the supersphere

A family of points `q i` of the supersphere, one for each place of a braid, is changed by a letter `σ_i` in the
way of a colouring: the upper strand keeps its value and the lower strand is reflected in it. This file
shows that such families correspond to the fixed families of `Slice.lean`, and restates the main theorem
with a colouring of the closed braid as its hypothesis.
-/

open ExteriorAlgebra TauCeti TauCeti.KnotTheory

namespace JonesFitting

namespace Super

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pairs `(A, C)`. -/
abbrev Pr (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :=
  ExteriorAlgebra R M × ExteriorAlgebra R M

/-- A pair of odd elements. -/
def OddP (y : Pr R M) : Prop := hat y.1 = -y.1 ∧ hat y.2 = -y.2

/-- The composite `T_0 ⋯ T_{i-1}` of the first `i` isometries. -/
def shears (y : ℕ → Pr R M) : ℕ → Tr R M → Tr R M
  | 0, v => v
  | i + 1, v => shears y i (shear (y i) v)

/-- The point `p_i`. -/
def pp (y : ℕ → Pr R M) (i : ℕ) : Tr R M := shears y i (toPt (y i))

theorem shears_congr {y y' : ℕ → Pr R M} : ∀ (i : ℕ), (∀ j < i, y j = y' j) → ∀ v,
    shears y i v = shears y' i v
  | 0, _, _ => rfl
  | i + 1, h, v => by
    rw [shears, shears, h i (Nat.lt_succ_self i), shears_congr i fun j hj => h j (by omega)]

theorem shears_isVec {y : ℕ → Pr R M} (hy : ∀ i, OddP (y i)) : ∀ (i : ℕ) {v : Tr R M}, IsVec v →
    IsVec (shears y i v)
  | 0, _, hv => hv
  | i + 1, _, hv => shears_isVec hy i (shear_isVec (hy i).1 (hy i).2 hv)

theorem shear_isPt' (h2 : NoTwo R M) {y : Pr R M} (hy : OddP y) {p : Tr R M} (hp : IsPt p) :
    IsPt (shear y p) ∧ IsPt (unshear y p) := by
  have := shear_isPt h2 (a := y.1) (b := y.2) (c := p.2.2) (d := p.2.1) ⟨hy.1, hy.2, hp.o2, hp.o1⟩
  rwa [toPt_of_isPt hp] at this

theorem shears_isPt (h2 : NoTwo R M) {y : ℕ → Pr R M} (hy : ∀ i, OddP (y i)) :
    ∀ (i : ℕ) {v : Tr R M}, IsPt v → IsPt (shears y i v)
  | 0, _, hv => hv
  | i + 1, _, hv => shears_isPt h2 hy i (shear_isPt' h2 (hy i) hv).1

theorem shears_sub (y : ℕ → Pr R M) : ∀ (i : ℕ) (v w : Tr R M),
    shears y i (v - w) = shears y i v - shears y i w
  | 0, _, _ => rfl
  | i + 1, v, w => by rw [shears, shear_sub, shears_sub y i]; rfl

theorem shears_sm (y : ℕ → Pr R M) {e : ExteriorAlgebra R M} (he : hat e = e) : ∀ (i : ℕ) (v : Tr R M),
    shears y i (sm e v) = sm e (shears y i v)
  | 0, _ => rfl
  | i + 1, v => by rw [shears, shear_sm he, shears_sm y he i]; rfl

theorem form_shears (h2 : NoTwo R M) {y : ℕ → Pr R M} (hy : ∀ i, OddP (y i)) : ∀ (i : ℕ) {v w : Tr R M},
    IsVec v → IsVec w → form (shears y i v) (shears y i w) = form v w
  | 0, _, _, _, _ => rfl
  | i + 1, _, _, hv, hw => by
    rw [shears, shears, form_shears h2 hy i (shear_isVec (hy i).1 (hy i).2 hv)
      (shear_isVec (hy i).1 (hy i).2 hw)]
    exact form_shear h2 (hy i).1 (hy i).2 hv hw

theorem shears_refl (h2 : NoTwo R M) {y : ℕ → Pr R M} (hy : ∀ i, OddP (y i)) (i : ℕ) {p v : Tr R M}
    (hp : IsVec p) (hv : IsVec v) :
    shears y i (refl p v) = refl (shears y i p) (shears y i v) :=
  refl_conj (g := shears y i) (shears_sub y i) (fun _ v he => shears_sm y he i v)
    (fun _ _ hv hw => form_shears h2 hy i hv hw) hp hv

theorem shears_injective (h2 : NoTwo R M) {y : ℕ → Pr R M} (hy : ∀ i, OddP (y i)) (i : ℕ) :
    Function.Injective (shears y i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih =>
    intro v w h
    have h1 := ih h
    rw [← (unshear_shear h2 (hy i).1 (hy i).2 v).1, ← (unshear_shear h2 (hy i).1 (hy i).2 w).1]
    exact congrArg _ h1

/-- The change of a sequence of pairs by a letter at the places `i`, `i + 1`. -/
def act (i : ℕ) (e : ℤˣ) (y : ℕ → Pr R M) : ℕ → Pr R M :=
  let r := if e = 1 then posImg (y i).1 (y (i + 1)).1 (y i).2 (y (i + 1)).2
    else negImg (y i).1 (y (i + 1)).1 (y i).2 (y (i + 1)).2
  fun m => if m = i then r.1 else if m = i + 1 then r.2 else y m

/-- The change of a colouring by a letter at the places `i`, `i + 1`. For a positive letter the strand from
the place `i + 1` passes over; for a negative letter the strand from the place `i`. -/
def colAct (i : ℕ) (e : ℤˣ) (q : ℕ → Tr R M) : ℕ → Tr R M := fun m =>
  if m = i then (if e = 1 then q (i + 1) else refl (q i) (q (i + 1)))
  else if m = i + 1 then (if e = 1 then refl (q (i + 1)) (q i) else q i)
  else q m

theorem act_ne {i m : ℕ} (e : ℤˣ) (y : ℕ → Pr R M) (h1 : m ≠ i) (h2 : m ≠ i + 1) :
    act i e y m = y m := by simp [act, h1, h2]

theorem colAct_self (i : ℕ) (e : ℤˣ) (q : ℕ → Tr R M) :
    colAct i e q i = if e = 1 then q (i + 1) else refl (q i) (q (i + 1)) := by simp [colAct]

theorem colAct_succ (i : ℕ) (e : ℤˣ) (q : ℕ → Tr R M) :
    colAct i e q (i + 1) = if e = 1 then refl (q (i + 1)) (q i) else q i := by simp [colAct]

theorem colAct_ne {i m : ℕ} (e : ℤˣ) (q : ℕ → Tr R M) (h1 : m ≠ i) (h2 : m ≠ i + 1) :
    colAct i e q m = q m := by simp [colAct, h1, h2]

/-- **Lemma 3 for every place.** The points `p_i` change like a colouring. -/
theorem pp_act (h2 : NoTwo R M) {y : ℕ → Pr R M} (hy : ∀ i, OddP (y i)) (i : ℕ) (e : ℤˣ) :
    pp (act i e y) = colAct i e (pp y) := by
  have h4 : Odd4 (y i).1 (y (i + 1)).1 (y i).2 (y (i + 1)).2 :=
    ⟨(hy i).1, (hy (i + 1)).1, (hy i).2, (hy (i + 1)).2⟩
  have hlow : ∀ m ≤ i, ∀ v, shears (act i e y) m v = shears y m v := fun m hm =>
    shears_congr m fun j hj => act_ne e y (by omega) (by omega)
  have h0 : act i e y i = (if e = 1 then posImg (y i).1 (y (i + 1)).1 (y i).2 (y (i + 1)).2
      else negImg (y i).1 (y (i + 1)).1 (y i).2 (y (i + 1)).2).1 := by simp [act]
  have h1 : act i e y (i + 1) = (if e = 1 then posImg (y i).1 (y (i + 1)).1 (y i).2 (y (i + 1)).2
      else negImg (y i).1 (y (i + 1)).1 (y i).2 (y (i + 1)).2).2 := by simp [act]
  have hpt : ∀ m, IsVec (toPt (y m)) := fun m => (isPt_toPt (hy m).1 (hy m).2).toIsVec
  have hsv : IsVec (shear (y i) (toPt (y (i + 1)))) := shear_isVec (hy i).1 (hy i).2 (hpt _)
  have hP := pos_identities h2 h4
  have hN := neg_identities h2 h4
  have hhigh : ∀ m v, shears (act i e y) (i + 2 + m) v = shears y (i + 2 + m) v := by
    intro m
    induction m with
    | zero =>
      intro v
      change shears (act i e y) i (shear (act i e y i) (shear (act i e y (i + 1)) v)) =
        shears y i (shear (y i) (shear (y (i + 1)) v))
      rw [hlow i le_rfl, h0, h1]
      congr 1
      by_cases he : e = 1
      · simp only [he, if_true]; exact hP.2.2 v
      · simp only [he, if_false]; exact hN.2.2 v
    | succ m ih =>
      intro v
      change shears (act i e y) (i + 2 + m) (shear (act i e y (i + 2 + m)) v) =
        shears y (i + 2 + m) (shear (y (i + 2 + m)) v)
      rw [ih, act_ne e y (by omega) (by omega)]
  funext m
  rcases lt_trichotomy m i with hm | rfl | hm
  · rw [pp, hlow m hm.le, colAct_ne e _ (by omega) (by omega), pp, act_ne e y (by omega) (by omega)]
  · rw [pp, hlow m le_rfl, h0, colAct_self]
    by_cases he : e = 1
    · simp only [he, if_true]; rw [hP.1]; rfl
    · simp only [he, if_false]; rw [hN.2.1, shears_refl h2 hy m (hpt m) hsv]; rfl
  · obtain rfl | hm' : m = i + 1 ∨ i + 2 ≤ m := by omega
    · rw [pp, shears, hlow i le_rfl, h0, h1, colAct_succ]
      by_cases he : e = 1
      · simp only [he, if_true]; rw [hP.2.1, shears_refl h2 hy i hsv (hpt i)]; rfl
      · simp only [he, if_false]; rw [hN.1]; rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
      rw [pp, hhigh, colAct_ne e _ (by omega) (by omega), pp, act_ne e y (by omega) (by omega)]

theorem act_odd {y : ℕ → Pr R M} (hy : ∀ i, OddP (y i)) (i : ℕ) (e : ℤˣ) (m : ℕ) :
    OddP (act i e y m) := by
  have h1 := (hy i).1
  have h2 := (hy i).2
  have h3 := (hy (i + 1)).1
  have h4 := (hy (i + 1)).2
  have h5 : hat (2 : ExteriorAlgebra R M) = 2 := map_ofNat hat 2
  simp only [act]
  split_ifs
  · constructor <;> simp [posImg, h1, h2, h3, h4, h5] <;> abel
  · constructor <;> simp [negImg, h1, h2, h3, h4, h5] <;> abel
  · constructor <;> simp [posImg, h1, h2, h3, h4, h5] <;> abel
  · constructor <;> simp [negImg, h1, h2, h3, h4, h5] <;> abel
  · exact hy m

/-- The sequence of points determines the sequence of pairs. -/
theorem pp_injective (h2 : NoTwo R M) {y y' : ℕ → Pr R M} (hy : ∀ i, OddP (y i))
    (h : pp y = pp y') : y = y' := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := congrFun h m
    rw [pp, pp, ← shears_congr (y := y) (y' := y') m ih] at h1
    have h3 := shears_injective h2 hy m h1
    exact Prod.ext (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.1) h3)

/-- The pairs that belong to a sequence of points, by recursion. -/
def unshears (y : ℕ → Pr R M) : ℕ → Tr R M → Tr R M
  | 0, v => v
  | i + 1, v => unshear (y i) (unshears y i v)

theorem shears_unshears (h2 : NoTwo R M) {y : ℕ → Pr R M} : ∀ (i : ℕ), (∀ j < i, OddP (y j)) →
    ∀ v, shears y i (unshears y i v) = v
  | 0, _, _ => rfl
  | i + 1, hy, v => by
    rw [shears, unshears]
    have := (unshear_shear h2 (hy i (Nat.lt_succ_self i)).1 (hy i (Nat.lt_succ_self i)).2
      (unshears y i v)).2
    rw [Prod.mk.eta] at this
    rw [this, shears_unshears h2 i fun j hj => hy j (by omega)]

theorem unshears_isPt (h2 : NoTwo R M) {y : ℕ → Pr R M} : ∀ (i : ℕ), (∀ j < i, OddP (y j)) →
    ∀ {v : Tr R M}, IsPt v → IsPt (unshears y i v)
  | 0, _, _, hv => hv
  | i + 1, hy, _, hv => (shear_isPt' h2 (hy i (Nat.lt_succ_self i))
      (unshears_isPt h2 i (fun j hj => hy j (by omega)) hv)).2

theorem unshears_congr {y y' : ℕ → Pr R M} : ∀ (i : ℕ), (∀ j < i, y j = y' j) → ∀ v,
    unshears y i v = unshears y' i v
  | 0, _, _ => rfl
  | i + 1, h, v => by
    rw [unshears, unshears, h i (Nat.lt_succ_self i), unshears_congr i fun j hj => h j (by omega)]

/-- Every sequence of points comes from a sequence of pairs. -/
theorem pp_surjective (h2 : NoTwo R M) {q : ℕ → Tr R M} (hq : ∀ i, IsPt (q i)) :
    ∃ y : ℕ → Pr R M, (∀ i, OddP (y i)) ∧ pp y = q := by
  -- the first `m` pairs, extended by zero
  have key : ∀ m, ∃ y : ℕ → Pr R M, (∀ i, OddP (y i)) ∧ ∀ i < m, pp y i = q i := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => 0, fun i => ⟨by simp, by simp⟩, fun i hi => absurd hi (by omega)⟩
    | succ m ih =>
      obtain ⟨y, hy, h⟩ := ih
      let v := unshears y m (q m)
      have hv : IsPt v := unshears_isPt h2 m (fun j _ => hy j) (hq m)
      let y' : ℕ → Pr R M := Function.update y m (v.2.2, v.2.1)
      have hlow : ∀ j < m, y' j = y j := fun j hj => Function.update_of_ne (by omega) _ _
      refine ⟨y', fun i => ?_, fun i hi => ?_⟩
      · by_cases him : i = m
        · subst him; simp only [y', Function.update_self]; exact ⟨hv.o2, hv.o1⟩
        · simp only [y', Function.update_of_ne him]; exact hy i
      · by_cases him : i = m
        · subst him
          rw [pp, shears_congr i hlow, show y' i = (v.2.2, v.2.1) from Function.update_self _ _ _,
            toPt_of_isPt hv]
          exact shears_unshears h2 i (fun j _ => hy j) _
        · have him' : i < m := by omega
          rw [pp, shears_congr i fun j hj => hlow j (by omega), hlow i him', ← h i him']; rfl
  choose y hy h using key
  -- the choices agree, because the points determine the pairs
  have hagree : ∀ m m' i, i < m → i < m' → y m i = y m' i := by
    intro m m' i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hi'
      have h1 : pp (y m) i = pp (y m') i := by rw [h m i hi, h m' i hi']
      rw [pp, pp, ← shears_congr (y := y m) (y' := y m') i
        fun j hj => ih j hj (by omega) (by omega)] at h1
      have h3 := shears_injective h2 (hy m) i h1
      exact Prod.ext (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.1) h3)
  refine ⟨fun i => y (i + 1) i, fun i => hy _ i, funext fun i => ?_⟩
  rw [← h (i + 1) i (Nat.lt_succ_self i), pp, pp,
    shears_congr (y' := y (i + 1)) i fun j hj => hagree _ _ j (by omega) (by omega)]

/-- The coordinates of the points are polynomials in the pairs. -/
theorem pp_mem {S : Subalgebra R (ExteriorAlgebra R M)} {y : ℕ → Pr R M}
    (hy : ∀ i, (y i).1 ∈ S ∧ (y i).2 ∈ S) (i : ℕ) :
    (pp y i).2.1 ∈ S ∧ (pp y i).2.2 ∈ S := by
  have h2 : ∀ x ∈ S, 2 * x ∈ S := fun x hx => by rw [two_mul]; exact S.add_mem hx hx
  have key : ∀ (i : ℕ) (v : Tr R M), v.1 ∈ S → v.2.1 ∈ S → v.2.2 ∈ S →
      (shears y i v).1 ∈ S ∧ (shears y i v).2.1 ∈ S ∧ (shears y i v).2.2 ∈ S := by
    intro i
    induction i with
    | zero => exact fun v h1 h2 h3 => ⟨h1, h2, h3⟩
    | succ i ih =>
      intro v h1 h3 h4
      obtain ⟨ha, hc⟩ := hy i
      exact ih _ (S.add_mem h1 (h2 _ (S.mul_mem ha h3)))
        (S.sub_mem h3 (S.mul_mem ha (S.mul_mem hc h3)))
        (S.add_mem (S.add_mem (h2 _ (S.mul_mem ha h1)) h4) (S.mul_mem ha (S.mul_mem hc h4)))
  exact (key i (toPt (y i)) (S.sub_mem S.one_mem (S.mul_mem (hy i).2 (hy i).1)) (hy i).2 (hy i).1).2

end Super

/-! ### Closed braids -/

open Super

/-- The effect of a braid word on a sequence of points: the letters act one after the other. -/
def colWord {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} :
    (ℕ → Tr R M) → BraidWord (n + 1) → ℕ → Tr R M
  | q, [] => q
  | q, l :: w => colWord (colAct (l.1 : ℕ) l.2 q) w

/-- A colouring of the closure of a braid word by the supersphere over the Grassmann algebra with `r` generators.
The place `i` at the top of the braid has the value `q i`; only the places `i ≤ n` matter. -/
structure Colouring (K : Type*) [Field K] {n : ℕ} (w : BraidWord (n + 1)) (r : ℕ)
    (q : ℕ → Tr K (Fin r → K)) : Prop where
  /-- All values are points of the supersphere. -/
  pt : ∀ i, IsPt (q i)
  /-- The first strand has the value `(1, 0, 0)`; so have the unused places. -/
  base : q 0 = (1, 0, 0)
  /-- The values at the bottom of the braid are those at the top. -/
  closed : colWord q w = q
  /-- The coordinates of the values generate the Grassmann algebra. -/
  gen : Algebra.adjoin K {b | ∃ i ≤ n, b = (q i).2.1 ∨ b = (q i).2.2} = ⊤

/-- The family of values that belongs to a sequence of pairs. -/
def toFam {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) (y : ℕ → Pr R M) :
    Fin (n + 1) ⊕ Fin (n + 1) → ExteriorAlgebra R M :=
  Sum.elim (fun i => (y i).1) fun i => (y i).2

theorem letterImg_toFam {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {n : ℕ}
    (y : ℕ → Pr K M) (l : Fin (n + 1 - 1) × ℤˣ) :
    letterImg (-1 : K) (-1) (BraidGroup.strand l.1, BraidGroup.strandSucc l.1, l.2) (toFam n y) =
      toFam n (act (l.1 : ℕ) l.2 y) := by
  have hj : ((BraidGroup.strand l.1 : Fin (n + 1)) : ℕ) = l.1 := by simp
  have hk : ((BraidGroup.strandSucc l.1 : Fin (n + 1)) : ℕ) = l.1 + 1 := by simp
  have e2 : (1 : K) - -1 = 2 := by norm_num
  have e3 : (-1 : K) - 1 = -2 := by norm_num
  have two : ∀ b : ExteriorAlgebra K M, (2 : K) • b = 2 * b := fun b => by
    rw [Algebra.smul_def, map_ofNat]
  funext g
  rcases g with i | i <;> by_cases he : l.2 = 1 <;> by_cases h1 : i = BraidGroup.strand l.1
  all_goals first
    | (have h1' : (i : ℕ) = l.1 := by rw [h1, hj]
       simp only [letterImg, toFam, act, he, h1, h1', hj, hk, Sum.elim_inl, Sum.elim_inr, if_true,
         if_false, e2, e3, two, posImg, negImg, neg_smul, one_smul, neg_neg, sub_neg_eq_add]
       done)
    | (have h1' : (i : ℕ) = l.1 := by rw [h1, hj]
       simp only [letterImg, toFam, act, he, h1, h1', hj, hk, Sum.elim_inl, Sum.elim_inr, if_true,
         if_false, e2, e3, two, posImg, negImg, neg_smul, one_smul, neg_neg, sub_neg_eq_add]
       abel1)
    | (have h1' : (i : ℕ) ≠ l.1 := fun h => h1 (Fin.ext (by rw [h, hj]))
       by_cases h2 : i = BraidGroup.strandSucc l.1
       · have h2' : (i : ℕ) = l.1 + 1 := by rw [h2, hk]
         have h3 : BraidGroup.strandSucc l.1 ≠ (BraidGroup.strand l.1 : Fin (n + 1)) :=
           (BraidGroup.strand_ne_strandSucc l.1).symm
         have h4 : (l.1 : ℕ) + 1 ≠ l.1 := by omega
         simp only [letterImg, toFam, act, he, h2, h3, h4, h2', hj, hk, Sum.elim_inl, Sum.elim_inr,
           if_true, if_false, e2, e3, two, posImg, negImg, neg_smul, one_smul, neg_neg, sub_neg_eq_add]
         try abel1
       · have h2' : (i : ℕ) ≠ l.1 + 1 := fun h => h2 (Fin.ext (by rw [h, hk]))
         simp only [letterImg, toFam, act, he, h1, h2, h1', h2', Sum.elim_inl, Sum.elim_inr, if_true,
           if_false])

/-- A colouring gives a fixed family. -/
theorem Colouring.exists_fixedFamily {K : Type*} [Field K] [CharZero K] {n r : ℕ}
    {w : BraidWord (n + 1)} {q : ℕ → Tr K (Fin r → K)} (hq : Colouring K w r q) :
    ∃ z, FixedFamily K w r z := by
  have h2 : NoTwo K (Fin r → K) := fun b hb => by
    have h3 : (2 : K) • b = 0 := by rw [Algebra.smul_def, map_ofNat]; exact hb
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  obtain ⟨y, hy, hyq⟩ := pp_surjective h2 hq.pt
  have hz0 : y 0 = 0 := by
    have h3 : toPt (y 0) = (1, 0, 0) := by rw [← hq.base, ← hyq]; rfl
    exact Prod.ext (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.1) h3)
  -- the action of a word on the pairs
  let aw : (ℕ → Pr K (Fin r → K)) → BraidWord (n + 1) → ℕ → Pr K (Fin r → K) := fun y w =>
    w.foldl (fun y l => act (l.1 : ℕ) l.2 y) y
  have h5 : ∀ (w : BraidWord (n + 1)) (y : ℕ → Pr K (Fin r → K)), (∀ i, OddP (y i)) →
      pp (aw y w) = colWord (pp y) w ∧ (∀ i, OddP (aw y w i)) ∧
        wordAct (-1 : K) (-1) (toFam n y) (letters w) = toFam n (aw y w) := by
    intro w
    induction w with
    | nil => exact fun y hy => ⟨rfl, hy, rfl⟩
    | cons l w ih =>
      intro y hy
      obtain ⟨a1, a2, a3⟩ := ih (act (l.1 : ℕ) l.2 y) (act_odd hy _ _)
      refine ⟨?_, a2, ?_⟩
      · rw [colWord, ← pp_act h2 hy]; exact a1
      · change wordAct (-1 : K) (-1) (letterImg (-1) (-1) _ (toFam n y)) (letters w) = _
        rw [letterImg_toFam]; exact a3
  obtain ⟨a1, a2, a3⟩ := h5 w y hy
  have h6 : aw y w = y := pp_injective h2 a2 (by rw [a1, hyq, hq.closed])
  refine ⟨toFam n y, ?_, ?_, ?_, by rw [a3, h6], ?_⟩
  · rintro (i | i)
    · exact (hy i).1
    · exact (hy i).2
  · change (y 0).1 = 0; rw [hz0]; rfl
  · change (y 0).2 = 0; rw [hz0]; rfl
  · rw [eq_top_iff, ← hq.gen]
    refine Algebra.adjoin_le ?_
    -- the unused places are replaced by zero
    let y' : ℕ → Pr K (Fin r → K) := fun i => if i ≤ n then y i else 0
    have h7 : ∀ i, (y' i).1 ∈ Algebra.adjoin K (Set.range (toFam n y)) ∧
        (y' i).2 ∈ Algebra.adjoin K (Set.range (toFam n y)) := by
      intro i
      by_cases hi : i ≤ n
      · simp only [y', hi, if_true]
        exact ⟨Algebra.subset_adjoin ⟨Sum.inl ⟨i, by omega⟩, rfl⟩,
          Algebra.subset_adjoin ⟨Sum.inr ⟨i, by omega⟩, rfl⟩⟩
      · simp only [y', hi, if_false]
        exact ⟨Subalgebra.zero_mem _, Subalgebra.zero_mem _⟩
    rintro b ⟨i, hi, hb⟩
    have h8 : q i = pp y' i := by
      rw [← hyq, pp, pp, shears_congr (y' := y') i fun j hj => by
        simp only [y']; rw [if_pos (by omega)]]
      simp only [y', hi, if_true]
    have h9 := pp_mem h7 i
    rw [← h8] at h9
    rcases hb with rfl | rfl
    · exact h9.1
    · exact h9.2

/-- **The theorem for closed braids, with a colouring as hypothesis.** Let the closure of the braid word `w` have `μ`
components, and suppose that the closed braid has a colouring by the supersphere over a Grassmann
algebra with `2 (μ - 1)` generators, over a field of characteristic zero, such that the first strand has
the value `(1, 0, 0)` and the coordinates of the values generate the algebra. Then the Jones polynomial of the
closure vanishes at `t = -1` to the order `μ - 1` exactly. -/
theorem order_eq_of_colouring {K : Type*} [Field K] [CharZero K] {n : ℕ} (w : BraidWord (n + 1))
    {q : ℕ → Tr K (Fin (2 * (numComponents w - 1)) → K)}
    (hq : Colouring K w (2 * (numComponents w - 1)) q) {m : ℤ} {c : Polynomial ℤ}
    (hV : IsExpansion w.closure.jonesPolynomial m c) :
    Polynomial.X ^ (numComponents w - 1) ∣ c ∧ Odd (c.coeff (numComponents w - 1)) ∧
      ¬ Polynomial.X ^ numComponents w ∣ c := by
  obtain ⟨z, hz⟩ := hq.exists_fixedFamily
  exact order_eq_of_fixedFamily w hz hV

/-- The quotient by the Jones polynomial of the trivial link, with a colouring as hypothesis. -/
theorem quotient_of_colouring {K : Type*} [Field K] [CharZero K] {n : ℕ} (w : BraidWord (n + 1))
    {q : ℕ → Tr K (Fin (2 * (numComponents w - 1)) → K)}
    (hq : Colouring K w (2 * (numComponents w - 1)) q) :
    ∃ W : LaurentPolynomial ℤ, w.closure.jonesPolynomial =
        (BraidWord.closure ([] : BraidWord (numComponents w - 1 + 1))).jonesPolynomial * inT W ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 W = 1 ∧
      Odd (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) W) := by
  obtain ⟨z, hz⟩ := hq.exists_fixedFamily
  exact quotient_of_fixedFamily w hz

/-- Divisibility for a colouring with any number `r` of parameters. -/
theorem X_pow_dvd_of_colouring {K : Type*} [Field K] [CharZero K] {n r : ℕ} (w : BraidWord (n + 1))
    {q : ℕ → Tr K (Fin r → K)} (hq : Colouring K w r q) {m : ℤ} {c : Polynomial ℤ}
    (hV : IsExpansion w.closure.jonesPolynomial m c) : (Polynomial.X : Polynomial ℤ) ^ (r / 2) ∣ c := by
  obtain ⟨z, hz⟩ := hq.exists_fixedFamily
  exact X_pow_dvd_of_fixedFamily w hz hV

end JonesFitting
