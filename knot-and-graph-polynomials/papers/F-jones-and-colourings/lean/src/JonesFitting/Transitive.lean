import JonesFitting.Frames

/-!
# Dual frames modulo 3

For an odd number of strands the braid group acts transitively on the functionals different from zero
(Lemma 14.2 of the paper). Here this is a game on region colours: the colour of a region may be
changed freely if its two neighbours have different colours. As a consequence, every independent family of
colourings with first colour `0` has a dual family of conjugates of letters.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ}

/-- The region colours `s'` can be reached from `s`, and only the regions `1, …, m` change. -/
def EE (n m : ℕ) (s s' : ℕ → ZMod 3) : Prop :=
  (∃ w : BraidWord (n + 1), after w s = s') ∧ ∀ k, k = 0 ∨ m < k → s' k = s k

theorem EE.refl (m : ℕ) (s : ℕ → ZMod 3) : EE n m s s := ⟨⟨[], rfl⟩, fun _ _ => rfl⟩

theorem EE.trans {m : ℕ} {s s' s'' : ℕ → ZMod 3} (h : EE n m s s') (h' : EE n m s' s'') :
    EE n m s s'' := by
  obtain ⟨⟨w, hw⟩, h1⟩ := h
  obtain ⟨⟨w', hw'⟩, h1'⟩ := h'
  exact ⟨⟨w ++ w', by rw [after_append, hw, hw']⟩, fun k hk => (h1' k hk).trans (h1 k hk)⟩

theorem EE.mono {m m' : ℕ} (hm : m ≤ m') {s s' : ℕ → ZMod 3} (h : EE n m s s') : EE n m' s s' :=
  ⟨h.1, fun k hk => h.2 k (hk.imp id fun h => by omega)⟩

/-- A region whose neighbours have different colours may get any colour. -/
theorem EE.set {m i : ℕ} (hi : i + 1 ≤ m) (hm : m ≤ n) {s : ℕ → ZMod 3} (h : s i ≠ s (i + 2))
    (v : ZMod 3) : EE n m s (Function.update s (i + 1) v) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hd : s i - s (i + 2) ≠ 0 := sub_ne_zero.2 h
  set e := (s (i + 1) - v) / (s i - s (i + 2)) with he
  refine ⟨⟨List.replicate e.val (⟨i, by omega⟩, 1), ?_⟩, fun k hk => ?_⟩
  · rw [after_replicate, ZMod.natCast_zmod_val]
    funext k
    by_cases hk : k = i + 1
    · subst hk
      rw [turn_at, Function.update_self, he, div_mul_cancel₀ _ hd]; ring
    · rw [turn_ne hk, Function.update_of_ne hk]
  · rw [Function.update_of_ne (by omega)]

/-- The last two regions can be made `0`, and the other regions keep a colour different from `0`. -/
def Win (n M : ℕ) (s : ℕ → ZMod 3) : Prop :=
  ∃ s', EE n (M + 2) s s' ∧ s' (M + 1) = 0 ∧ s' (M + 2) = 0 ∧ ∃ j, 1 ≤ j ∧ j ≤ M ∧ s' j ≠ 0

theorem Win.of_EE {M : ℕ} {s s' : ℕ → ZMod 3} (h : EE n (M + 2) s s') (h' : Win n M s') : Win n M s := by
  obtain ⟨t, ht, h1⟩ := h'
  exact ⟨t, h.trans ht, h1⟩

theorem win_one {M : ℕ} (hM : 1 ≤ M) (hn : M + 2 ≤ n) {s : ℕ → ZMod 3} (h3 : s (M + 3) = 0)
    (h0 : s M ≠ 0) (h1 : s (M + 1) ≠ 0) : Win n M s := by
  have e1 : EE n (M + 2) s (Function.update s (M + 2) 0) :=
    EE.set (i := M + 1) (by omega) hn (by rw [h3]; exact h1) 0
  set s1 := Function.update s (M + 2) 0 with hs1
  have a0 : s1 M = s M := Function.update_of_ne (by omega) _ _
  have a2 : s1 (M + 2) = 0 := Function.update_self _ _ _
  have e2 : EE n (M + 2) s1 (Function.update s1 (M + 1) 0) :=
    EE.set (i := M) (by omega) hn (by rw [a0, a2]; exact h0) 0
  refine ⟨_, e1.trans e2, Function.update_self _ _ _, ?_, M, hM, le_rfl, ?_⟩
  · rw [Function.update_of_ne (by omega), a2]
  · rw [Function.update_of_ne (by omega), a0]; exact h0

theorem win_two {M : ℕ} (hM : 1 ≤ M) (hn : M + 2 ≤ n) {s : ℕ → ZMod 3} (h3 : s (M + 3) = 0)
    (h1 : s (M + 1) ≠ 0) : Win n M s := by
  by_cases h0 : s M = 0
  swap
  · exact win_one hM hn h3 h0 h1
  obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by omega⟩
  by_cases ho : s L = s (L + 2)
  swap
  · refine Win.of_EE (EE.set (i := L) (by omega) hn ho 1) (win_one hM hn ?_ ?_ ?_)
    · rw [Function.update_of_ne (by omega)]; exact h3
    · rw [Function.update_self]; decide
    · rw [Function.update_of_ne (by omega)]; exact h1
  · -- the colours are `(q, 0, q, r)`
    have e1 : EE n (L + 1 + 2) s (Function.update s (L + 3) 1) :=
      EE.set (i := L + 2) (by omega) hn (by rw [show L + 2 + 2 = L + 1 + 3 by ring, h3]; exact h1) 1
    set s1 := Function.update s (L + 3) 1 with hs1
    have a0 : s1 L = s L := Function.update_of_ne (by omega) _ _
    have a1 : s1 (L + 1) = 0 := (Function.update_of_ne (by omega) _ _).trans h0
    have a3 : s1 (L + 3) = 1 := Function.update_self _ _ _
    have a4 : s1 (L + 4) = 0 := (Function.update_of_ne (by omega) _ _).trans h3
    have e2 : EE n (L + 1 + 2) s1 (Function.update s1 (L + 2) 0) :=
      EE.set (i := L + 1) (by omega) hn (by rw [a1, a3]; decide) 0
    set s2 := Function.update s1 (L + 2) 0 with hs2
    have b0 : s2 L = s L := (Function.update_of_ne (by omega) _ _).trans a0
    have b2 : s2 (L + 2) = 0 := Function.update_self _ _ _
    have b3 : s2 (L + 3) = 1 := (Function.update_of_ne (by omega) _ _).trans a3
    have b4 : s2 (L + 4) = 0 := (Function.update_of_ne (by omega) _ _).trans a4
    have e3 : EE n (L + 1 + 2) s2 (Function.update s2 (L + 1) (-1)) :=
      EE.set (i := L) (by omega) hn (by rw [b0, b2, ho]; exact h1) (-1)
    set s3 := Function.update s2 (L + 1) (-1) with hs3
    have c1 : s3 (L + 1) = -1 := Function.update_self _ _ _
    have c3 : s3 (L + 3) = 1 := (Function.update_of_ne (by omega) _ _).trans b3
    have c4 : s3 (L + 4) = 0 := (Function.update_of_ne (by omega) _ _).trans b4
    have e4 : EE n (L + 1 + 2) s3 (Function.update s3 (L + 2) 1) :=
      EE.set (i := L + 1) (by omega) hn (by rw [c1, c3]; decide) 1
    refine Win.of_EE (((e1.trans e2).trans e3).trans e4) (win_one hM hn ?_ ?_ ?_)
    · exact (Function.update_of_ne (by omega) _ _).trans c4
    · rw [Function.update_of_ne (by omega), c1]; decide
    · rw [Function.update_self]; decide

theorem win_four {M : ℕ} (hM : 1 ≤ M) (hn : M + 2 ≤ n) {s : ℕ → ZMod 3} (h3 : s (M + 3) = 0)
    (h : s M ≠ s (M + 2)) : Win n M s := by
  refine Win.of_EE (EE.set (i := M) (by omega) hn h 1) (win_two hM hn ?_ ?_)
  · rw [Function.update_of_ne (by omega)]; exact h3
  · rw [Function.update_self]; decide

/-- **Transitivity** for an even number of regions between two regions of colour `0`. -/
theorem reach_one (k : ℕ) : 2 * k + 2 ≤ n → ∀ s : ℕ → ZMod 3, s 0 = 0 → s (2 * k + 3) = 0 →
    (∃ j, 1 ≤ j ∧ j ≤ 2 * k + 2 ∧ s j ≠ 0) →
    ∃ s', EE n (2 * k + 2) s s' ∧ s' 1 = 1 ∧ ∀ j, 2 ≤ j → j ≤ 2 * k + 2 → s' j = 0 := by
  induction k with
  | zero =>
    intro hn s h0 h3 hs
    -- it is enough to treat the case in which the second colour is not zero
    have key : ∀ s : ℕ → ZMod 3, s 0 = 0 → s 3 = 0 → s 2 ≠ 0 →
        ∃ s', EE n 2 s s' ∧ s' 1 = 1 ∧ ∀ j, 2 ≤ j → j ≤ 2 → s' j = 0 := by
      intro s h0 h3 h2
      have e1 : EE n 2 s (Function.update s 1 1) :=
        EE.set (i := 0) (by omega) hn (by rw [h0]; exact h2.symm) 1
      have e2 : EE n 2 (Function.update s 1 1) (Function.update (Function.update s 1 1) 2 0) := by
        refine EE.set (i := 1) (by omega) hn ?_ 0
        rw [Function.update_self, Function.update_of_ne (by omega), h3]; decide
      refine ⟨_, e1.trans e2, ?_, fun j h1 h2 => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [show j = 2 by omega, Function.update_self]
    by_cases h2 : s 2 = 0
    · obtain ⟨j, hj1, hj2, hj⟩ := hs
      have h1 : s 1 ≠ 0 := by
        rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · exact hj
        · exact absurd h2 hj
      have e1 : EE n 2 s (Function.update s 2 1) :=
        EE.set (i := 1) (by omega) hn (by rw [h3]; exact h1) 1
      obtain ⟨s', e2, h'⟩ := key (Function.update s 2 1)
        ((Function.update_of_ne (by omega) _ _).trans h0)
        ((Function.update_of_ne (by omega) _ _).trans h3) (by rw [Function.update_self]; decide)
      exact ⟨s', e1.trans e2, h'⟩
    · exact key s h0 h3 h2
  | succ k ih =>
    intro hn s h0 h3 hs
    have hn' : 2 * k + 2 + 2 ≤ n := by omega
    have h3' : s (2 * k + 2 + 3) = 0 := h3
    have hw : Win n (2 * k + 2) s := by
      by_cases h1 : s (2 * k + 2 + 1) = 0
      swap
      · exact win_two (by omega) hn' h3' h1
      by_cases h2 : s (2 * k + 2) = s (2 * k + 2 + 2)
      swap
      · exact win_four (by omega) hn' h3' h2
      by_cases h4 : s (2 * k + 2 + 2) = 0
      · refine ⟨s, EE.refl _ s, h1, h4, ?_⟩
        obtain ⟨j, hj1, hj2, hj⟩ := hs
        refine ⟨j, hj1, ?_, hj⟩
        by_contra hj3
        rcases (by omega : j = 2 * k + 2 + 1 ∨ j = 2 * k + 2 + 2) with rfl | rfl
        · exact hj h1
        · exact hj h4
      · obtain ⟨s', e, _, h6⟩ := ih (by omega) s h0 h1 ⟨2 * k + 2, by omega, le_rfl, by rwa [h2]⟩
        refine Win.of_EE (e.mono (by omega)) (win_four (by omega) hn' ?_ ?_)
        · rw [e.2 _ (Or.inr (by omega))]; exact h3'
        · rw [h6 _ (by omega) le_rfl, e.2 _ (Or.inr (by omega))]; exact Ne.symm h4
    obtain ⟨s', e, h1, h2, h4⟩ := hw
    obtain ⟨s'', e', h5, h6⟩ := ih (by omega) s' ((e.2 0 (Or.inl rfl)).trans h0) h1 h4
    refine ⟨s'', e.trans (e'.mono (by omega)), h5, fun j hj1 hj2 => ?_⟩
    by_cases hj : j ≤ 2 * k + 2
    · exact h6 j hj1 hj
    · rw [e'.2 _ (Or.inr (by omega))]
      rcases (by omega : j = 2 * k + 2 + 1 ∨ j = 2 * k + 2 + 2) with rfl | rfl
      · exact h1
      · exact h2

/-- Every functional different from zero is given by a conjugate of the first letter. -/
theorem exists_conj (hn : Even n) (h0 : 0 < n) (s : ℕ → ZMod 3) (hs0 : s 0 = 0)
    (hs : ∀ k, n + 1 ≤ k → s k = 0) (hne : ∃ j, s j ≠ 0) :
    ∃ γ : Conj n, ∀ a : ℕ → ZMod 3, ht γ.1 γ.2 a = kap s (col a : Fin (n + 1) → ZMod 3) := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 2 := by
    obtain ⟨r, hr⟩ := hn; exact ⟨r - 1, by omega⟩
  obtain ⟨j, hj⟩ := hne
  have hj1 : 1 ≤ j := by
    by_contra h; rw [show j = 0 by omega] at hj; exact hj hs0
  have hj2 : j ≤ 2 * k + 2 := by
    by_contra h; exact hj (hs j (by omega))
  obtain ⟨s', ⟨⟨g, hg⟩, he⟩, h1, h2⟩ := reach_one (n := n) k (by omega) s hs0 (hs _ (by omega))
    ⟨j, hj1, hj2, hj⟩
  refine ⟨(g, ⟨0, by omega⟩), fun a => ?_⟩
  have h3 := kap_burau g s (toR (ZMod 3) (binv g) *ᵥ col a)
  rw [Matrix.mulVec_mulVec, mul_binv, Matrix.one_mulVec, binv_col, hg] at h3
  rw [h3]
  have h4 : ∀ m, s' m = if m = 1 then 1 else 0 := by
    intro m
    by_cases hm : m = 1
    · rw [hm, h1]; rfl
    · rw [ite_eq_right hm]
      by_cases hm2 : 2 ≤ m ∧ m ≤ 2 * k + 2
      · exact h2 m hm2.1 hm2.2
      · rw [he m (by omega)]
        by_cases hm0 : m = 0
        · rw [hm0, hs0]
        · exact hs m (by omega)
  have h5 : (fun m : Fin (n + 1) => s' (m + 1) - s' m) = dv (ZMod 3) n 0 := by
    funext m
    rw [h4, h4, dv]
    simp
  have h6 : kap s' (col (after g a) : Fin (n + 1) → ZMod 3) = dv (ZMod 3) n 0 ⬝ᵥ col (after g a) := by
    rw [← h5]; rfl
  rw [h6, dv_dot (by omega), ht]
  simp only [col]; ring

/-- **Dual frames.** A family of colourings that has a left inverse and first colours `0` has a dual
family of conjugates of letters. -/
theorem exists_dual (hn : Even n) (h0 : 0 < n) {r : ℕ} (a : Fin r → ℕ → ZMod 3)
    (ha : ∀ j, a j 0 = 0 ∧ a j 1 = 0) (P : Matrix (Fin r) (Fin (n + 1)) (ZMod 3))
    (hP : P * YY n a = 1) : ∃ γ : Fin r → Conj n, HH γ a = 1 := by
  have key : ∀ j : Fin r, ∃ γ : Conj n, ∀ k, ht γ.1 γ.2 (a k) = (1 : Matrix (Fin r) (Fin r) (ZMod 3)) j k := by
    intro j
    -- the partial sums of the row `j`, corrected at the first place
    let q : ℕ → ZMod 3 := fun k => if h : k < n + 1 then (if k = 0 then 0 else P j ⟨k, h⟩) else 0
    let T : ZMod 3 := ∑ m ∈ Finset.range (n + 1), q m
    let s : ℕ → ZMod 3 := fun k => if k = 0 then 0 else (∑ m ∈ Finset.range k, q m) - T
    have hs1 : ∀ k : Fin n, s (k + 1 + 1) - s (k + 1) = P j k.succ := by
      intro k
      have h1 : q (k + 1) = P j k.succ := by
        have : (k : ℕ) + 1 < n + 1 := by omega
        simp only [q, this, dite_true]; rw [ite_eq_right (by omega)]; rfl
      simp only [s, Finset.sum_range_succ _ ((k : ℕ) + 1)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), h1]; ring
    have hval : ∀ k, kap s (col (a k) : Fin (n + 1) → ZMod 3) =
        (1 : Matrix (Fin r) (Fin r) (ZMod 3)) j k := by
      intro k
      rw [← hP, Matrix.mul_apply, kap]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [YY, col, (ha k).1, (ha k).2]
      · rw [Fin.val_succ, hs1]; rfl
    obtain ⟨γ, hγ⟩ := exists_conj hn h0 s (by simp [s]) (fun k hk => by
        have h1 : ∀ m, n + 1 ≤ m → q m = 0 := fun m hm => dite_eq_right (by omega)
        have h2 : ∑ m ∈ Finset.range k, q m = T :=
          (Finset.sum_subset (Finset.range_subset_range.2 hk) fun m _ hm =>
            h1 m (by simpa using hm)).symm
        simp only [s]; rw [ite_eq_right (by omega), h2, sub_self]) (by
        by_contra hne
        push_neg at hne
        have h1 := hval j
        rw [one_apply_eq] at h1
        simp [kap, hne] at h1)
    exact ⟨γ, fun k => (hγ _).trans (hval k)⟩
  choose γ hγ using key
  exact ⟨γ, by ext j k; exact hγ j k⟩

end JonesFitting
