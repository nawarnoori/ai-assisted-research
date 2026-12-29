import PaperB.Tangle

/-!
# Directions on the strands of a closed word in crossings and hooks

`Path W o o' z` says: if the strands enter the word `W` with the directions `o` (`true` means
upwards), they can leave it with the directions `o'`. At a crossing the two directions are
exchanged, at a hook the two strands have opposite directions on each side. The number `z` is the sum
of the signs of the crossings.

`exists_oriented` turns a path with `o = o'` into an oriented diagram with writhe `z`.
-/

open TauCeti TauCeti.PDCode TauCeti.BraidGroup

namespace PaperB

variable {m : ℕ}

/-- The sign of a crossing `σ ^ ε` of two strands with the directions `x` and `y`. -/
def sgn (ε : ℤˣ) (x y : Bool) : ℤ := if x = y then ε else -ε

/-- Directions of the strands along a word, and the sum of the signs of the crossings. -/
inductive Path : TangleWord m → (Fin m → Bool) → (Fin m → Bool) → ℤ → Prop
  | nil (o : Fin m → Bool) : Path [] o o 0
  | cross (i : Fin (m - 1)) (ε : ℤˣ) {W : TangleWord m} (o : Fin m → Bool) {o' : Fin m → Bool}
      {z : ℤ} (h : Path W (o ∘ transposition i) o' z) :
      Path (.cross i ε :: W) o o' (sgn ε (o (strand i)) (o (strandSucc i)) + z)
  | hook (i : Fin (m - 1)) {W : TangleWord m} (o o₁ : Fin m → Bool) {o' : Fin m → Bool} {z : ℤ}
      (h₀ : o (strand i) ≠ o (strandSucc i)) (h₁ : o₁ (strand i) ≠ o₁ (strandSucc i))
      (h₂ : ∀ p, p ≠ strand i → p ≠ strandSucc i → o₁ p = o p) (h : Path W o₁ o' z) :
      Path (.hook i :: W) o o' z

theorem Path.append {W W' : TangleWord m} {o o₁ o' : Fin m → Bool} {z z' : ℤ}
    (h : Path W o o₁ z) (h' : Path W' o₁ o' z') : Path (W ++ W') o o' (z + z') := by
  induction h with
  | nil o => simpa using h'
  | cross i ε o _ ih => rw [add_assoc]; exact .cross i ε o (ih h')
  | hook i o o₂ h₀ h₁ h₂ _ ih => exact .hook i o o₂ h₀ h₁ h₂ (ih h')

/-! ### The local data of a diagram -/

/-- The data at a crossing: which strand is over, and the directions at the four slots. -/
abbrev Datum := Bool × (Fin 4 → Bool)

/-- Entry number `j` of a list of data. -/
def entry (L : List Datum) (j : ℕ) : Datum := (L[j]?).getD (true, fun _ => true)

/-- The list `L` describes over-strands and directions of the diagram `D`. -/
structure Ori (D : Code) (L : List Datum) : Prop where
  len : L.length = D.1
  half : D.2.halfEdge = 1
  ov : ∀ j : Fin D.1, D.2.overPair j = (entry L j).1
  edge : ∀ (j j' : Fin D.1) (k k' : Fin 4),
    D.2.edgePair.val (crossingSlotEquiv _ (j, k)) = crossingSlotEquiv _ (j', k') →
      (entry L j').2 k' = !(entry L j).2 k

theorem entry_eraseIdx {n : ℕ} (L : List Datum) (c : Fin (n + 1)) (i : Fin n) :
    entry (L.eraseIdx c) i = entry L (c.succAbove i) := by
  unfold entry
  rw [List.getElem?_eraseIdx]
  congr 1
  by_cases h : i.1 < c.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; rfl

theorem Ori.resolve {D : Code} {L : List Datum} (h : Ori D L) {p : ℕ} (hp : p < D.1)
    (hb : (entry L p).1 = true)
    (hs : ∀ k, (entry L p).2 (slotSmoothing false k) = !(entry L p).2 k) :
    Ori (resolveAt p D) (L.eraseIdx p) := by
  obtain ⟨n, D⟩ := D
  obtain _ | n := n
  · exact absurd hp (Nat.not_lt_zero _)
  obtain ⟨len, half, ov, edge⟩ := h
  dsimp only at len half ov edge
  have hp' : p < n + 1 := hp
  rw [resolveAt_succ D hp']
  have hc : ∀ j k, D.crossing j k = crossingSlotEquiv _ (j, k) := by
    intro j k; rw [crossing_apply, half]; rfl
  have hE : ∀ i k, (entry (L.eraseIdx p) (i : Fin n)).2 k =
      (entry L ((⟨p, hp'⟩ : Fin (n + 1)).succAbove i)).2 k := by
    intro i k; rw [← entry_eraseIdx L ⟨p, hp'⟩ i]
  refine ⟨?_, by simp, ?_, ?_⟩
  · dsimp only
    rw [List.length_eraseIdx_of_lt (by omega)]; omega
  · intro j
    dsimp only
    rw [resolveCrossing_overPair, ov, ← entry_eraseIdx L ⟨p, hp'⟩ j]
  · intro i j' k k' h'
    dsimp only at h'
    have hbit : (bif false then D.overPair ⟨p, hp'⟩ else !D.overPair ⟨p, hp'⟩) = false := by
      rw [ov]; simp [hb]
    obtain ⟨j, l, h⟩ := follow_arc D ⟨p, hp'⟩ false i k
    have h2 := (resolve_edge D ⟨p, hp'⟩ false false hbit h).symm.trans h'
    have h3 := (crossingSlotEquiv _).injective h2
    rw [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    dsimp only
    rw [hE, hE]
    simp only [hc] at h
    rcases h with h | ⟨r, h₁, h₂⟩ | ⟨r, r', h₁, h₂, h₃⟩
    · exact edge _ _ _ _ h
    · have e₁ := edge _ _ _ _ h₁
      have e₂ := edge _ _ _ _ h₂
      dsimp only at e₁ e₂
      rw [e₂, hs, e₁]; simp
    · have e₁ := edge _ _ _ _ h₁
      have e₂ := edge _ _ _ _ h₂
      have e₃ := edge _ _ _ _ h₃
      dsimp only at e₁ e₂ e₃
      rw [e₃, hs, e₂, hs, e₁]; simp

/-! ### The data of a word -/

/-- The directions at the four slots of a letter on the strands `i, i + 1`. The strands have the
directions `o` below and `o₁` above the letter. -/
def slots (i : Fin (m - 1)) (o o₁ : Fin m → Bool) : Fin 4 → Bool :=
  ![!o (strandSucc i), o₁ (strandSucc i), o₁ (strand i), !o (strand i)]

/-- The data of a letter. -/
def datum (x : Piece m) (o o₁ : Fin m → Bool) : Datum :=
  (decide (x.base.2 = 1), slots x.base.1 o o₁)

/-- The data of all letters. The strands have the directions `lev j` below the letter `j`. -/
def fullData : TangleWord m → (ℕ → Fin m → Bool) → List Datum
  | [], _ => []
  | x :: W, lev => datum x (lev 0) (lev 1) :: fullData W fun j => lev (j + 1)

/-- The data of the crossings only. -/
def keptData : TangleWord m → (ℕ → Fin m → Bool) → List Datum
  | [], _ => []
  | .cross i ε :: W, lev => datum (.cross i ε) (lev 0) (lev 1) :: keptData W fun j => lev (j + 1)
  | .hook _ :: W, lev => keptData W fun j => lev (j + 1)

/-- The condition on the directions at one letter. -/
def StepOK : Piece m → (Fin m → Bool) → (Fin m → Bool) → Prop
  | .cross i _, o, o₁ => o₁ = o ∘ transposition i
  | .hook i, o, o₁ => o (strand i) ≠ o (strandSucc i) ∧ o₁ (strand i) ≠ o₁ (strandSucc i) ∧
      ∀ p, p ≠ strand i → p ≠ strandSucc i → o₁ p = o p

/-- The condition on the directions at all letters. -/
def Good : TangleWord m → (ℕ → Fin m → Bool) → Prop
  | [], _ => True
  | x :: W, lev => StepOK x (lev 0) (lev 1) ∧ Good W fun j => lev (j + 1)

/-- The sign of a crossing with given data. -/
def dataSign (x : Datum) : ℤ := if Bool.xor (x.2 0) (x.2 1) = x.1 then 1 else -1

/-- Put a new lowest level in front. -/
def pushLev (o : Fin m → Bool) (lev : ℕ → Fin m → Bool) : ℕ → Fin m → Bool
  | 0 => o
  | j + 1 => lev j

theorem Path.exists_levels {W : TangleWord m} {o o' : Fin m → Bool} {z : ℤ} (h : Path W o o' z) :
    ∃ lev : ℕ → Fin m → Bool, lev 0 = o ∧ lev W.length = o' ∧ Good W lev ∧
      ((keptData W lev).map dataSign).sum = z := by
  induction h with
  | nil o => exact ⟨fun _ => o, rfl, rfl, trivial, rfl⟩
  | cross i ε o _ ih =>
    obtain ⟨lev, h0, h1, h2, h3⟩ := ih
    refine ⟨pushLev o lev, rfl, h1, ⟨h0, h2⟩, ?_⟩
    rw [keptData, List.map_cons, List.sum_cons]
    congr 1
    change dataSign (datum _ o (lev 0)) = _
    rw [h0]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      cases hx : o (strand i) <;> cases hy : o (strandSucc i) <;>
      simp [dataSign, datum, slots, Piece.base, sgn, hx, hy]
  | hook i o o₁ h₀ h₁ h₂ _ ih =>
    obtain ⟨lev, h0, h1, h2, h3⟩ := ih
    refine ⟨pushLev o lev, rfl, h1, ⟨⟨h₀, ?_, ?_⟩, h2⟩, h3⟩
    · change lev 0 _ ≠ lev 0 _; rw [h0]; exact h₁
    · intro p hp hp'; change lev 0 _ = _; rw [h0]; exact h₂ p hp hp'

theorem length_fullData (W : TangleWord m) : ∀ lev, (fullData W lev).length = W.length := by
  induction W with
  | nil => intro lev; rfl
  | cons x W ih => intro lev; simp [fullData, ih]

theorem entry_cons_zero (x : Datum) (L : List Datum) : entry (x :: L) 0 = x := rfl

theorem entry_cons_succ (x : Datum) (L : List Datum) (j : ℕ) :
    entry (x :: L) (j + 1) = entry L j := by simp [entry]

theorem entry_fullData (W : TangleWord m) : ∀ (lev : ℕ → Fin m → Bool) (j : ℕ) (hj : j < W.length),
    entry (fullData W lev) j = datum W[j] (lev j) (lev (j + 1)) := by
  induction W with
  | nil => intro lev j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons x W ih =>
    intro lev j hj
    cases j with
    | zero => rfl
    | succ j =>
      rw [fullData, entry_cons_succ, ih _ j (by simpa using hj)]; rfl

theorem Good.step (W : TangleWord m) : ∀ (lev : ℕ → Fin m → Bool), Good W lev →
    ∀ (j : ℕ) (hj : j < W.length), StepOK W[j] (lev j) (lev (j + 1)) := by
  induction W with
  | nil => intro lev _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons x W ih =>
    intro lev h j hj
    cases j with
    | zero => exact h.1
    | succ j => exact ih _ h.2 j (by simpa using hj)

theorem StepOK.apply_eq {x : Piece m} {o o₁ : Fin m → Bool} (h : StepOK x o o₁) {p : Fin m}
    (hp : p ≠ strand x.base.1) (hp' : p ≠ strandSucc x.base.1) : o₁ p = o p := by
  cases x with
  | cross i ε =>
    change o₁ = _ at h
    rw [h, Function.comp_apply, transposition_eq_swap, 
      Equiv.swap_apply_of_ne_of_ne (show p ≠ strand i from hp) (show p ≠ strandSucc i from hp')]
  | hook i => exact h.2.2 p hp hp'

section Base

variable (W : TangleWord m) (lev : ℕ → Fin m → Bool)

theorem base_getElem {j : ℕ} (hj : j < (base W).length) :
    (base W)[j] = (W[j]'(by simpa [base] using hj)).base := by simp [base]

/-- The direction on the strand `p` does not change between two letters that meet `p`. -/
theorem lev_const (hG : Good W lev) (p : Fin m) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ W.length)
    (h : ∀ x : Fin (base W).length, a ≤ x.1 → x.1 < b → x ∉ (base W).crossingsAt p) :
    lev a p = lev b p := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [ih (by omega) fun x hx hx' => h x hx (by omega)]
    have hbl : b < (base W).length := by simp [base]; omega
    have h1 := h ⟨b, hbl⟩ hab (Nat.lt_succ_self b)
    rw [BraidWord.mem_crossingsAt, base_getElem] at h1
    push Not at h1
    exact ((Good.step W lev hG b (by omega)).apply_eq h1.1 h1.2).symm

/-- Following a strand upwards to the next letter, its direction does not change. -/
theorem lev_next (hG : Good W lev) (hc : lev W.length = lev 0) (p : Fin m)
    {j : Fin (base W).length} (hj : j ∈ (base W).crossingsAt p) :
    lev (j + 1) p = lev ((base W).nextCrossing p j) p := by
  have hlen : (base W).length = W.length := by simp [base]
  have hs := (List.sortedLT_iff_pairwise.1 ((base W).sortedLT_crossingsAt p))
  rw [List.pairwise_iff_getElem] at hs
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hj
  have e := (base W).nextCrossing_apply_getElem p k hk
  have hmono : ∀ r r' (hr : r < ((base W).crossingsAt p).length) (hr' : r' < ((base W).crossingsAt p).length), r ≤ r' → ((base W).crossingsAt p)[r] ≤ ((base W).crossingsAt p)[r'] := by
    intro r r' hr hr' h
    rcases h.lt_or_eq with h | rfl
    · exact (hs r r' hr hr' h).le
    · exact le_rfl
  by_cases hk1 : k + 1 < ((base W).crossingsAt p).length
  · have hmod : (k + 1) % ((base W).crossingsAt p).length = k + 1 := Nat.mod_eq_of_lt hk1
    have e1 : (base W).nextCrossing p ((base W).crossingsAt p)[k] = ((base W).crossingsAt p)[k + 1] := e.trans (by congr 1)
    rw [e1]
    refine lev_const W lev hG p (hs k (k + 1) hk hk1 (by omega)) (by omega) ?_
    intro x hx hx' hxL
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hxL
    rcases Nat.lt_or_ge k r with h | h
    · exact absurd (hmono (k + 1) r hk1 hr h) (not_le.2 hx')
    · have := hmono r k hr hk h
      rw [Fin.le_def] at this; omega
  · have hmod : (k + 1) % ((base W).crossingsAt p).length = 0 := by
      rw [show k + 1 = ((base W).crossingsAt p).length by omega, Nat.mod_self]
    have e1 : (base W).nextCrossing p ((base W).crossingsAt p)[k] = ((base W).crossingsAt p)[0]'(by omega) := e.trans (by congr 1)
    rw [e1]
    have h1 : lev (((base W).crossingsAt p)[k].1 + 1) p = lev W.length p := by
      refine lev_const W lev hG p (by omega) le_rfl ?_
      intro x hx _ hxL
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hxL
      have := hmono r k hr hk (by omega)
      rw [Fin.le_def] at this; omega
    have h2 : lev 0 p = lev (((base W).crossingsAt p)[0]'(by omega)).1 p := by
      refine lev_const W lev hG p (Nat.zero_le _) (by omega) ?_
      intro x _ hx hxL
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hxL
      exact absurd (hmono 0 r (by omega) hr (Nat.zero_le _)) (not_le.2 hx)
    rw [h1, hc, h2]

theorem slots_out (i : Fin (m - 1)) (o o₁ : Fin m → Bool) {p : Fin m}
    (hp : p = strand i ∨ p = strandSucc i) :
    slots i o o₁ (if p = strand i then 2 else 1) = o₁ p := by
  rcases hp with rfl | rfl
  · simp [slots]
  · rw [if_neg (strand_ne_strandSucc i).symm]; simp [slots]

theorem slots_in (i : Fin (m - 1)) (o o₁ : Fin m → Bool) {p : Fin m}
    (hp : p = strand i ∨ p = strandSucc i) :
    slots i o o₁ (if p = strand i then 3 else 0) = !o p := by
  rcases hp with rfl | rfl
  · simp [slots]
  · rw [if_neg (strand_ne_strandSucc i).symm]; simp [slots]

theorem ori_braidCode (hG : Good W lev) (hc : lev W.length = lev 0) :
    Ori (braidCode (base W)) (fullData W lev) := by
  have hlen : (base W).length = W.length := by simp [base]
  have hentry : ∀ j : Fin (base W).length, entry (fullData W lev) j =
      (decide ((base W)[j.1].2 = 1), slots (base W)[j.1].1 (lev j) (lev (j + 1))) := by
    intro j
    rw [entry_fullData W lev j (by omega), datum, base_getElem]
  have hout : ∀ (j j' : Fin (base W).length) (k k' : Fin 4), (k = 1 ∨ k = 2) →
      (base W).closure.edgePair.val (crossingSlotEquiv _ (j, k)) = crossingSlotEquiv _ (j', k') →
      (entry (fullData W lev) j').2 k' = !(entry (fullData W lev) j).2 k := by
    intro j j' k k' hk h
    obtain ⟨p, hp, rfl⟩ : ∃ p, j ∈ (base W).crossingsAt p ∧ (base W).outgoingSlot j p = k := by
      rcases hk with rfl | rfl
      · exact ⟨_, (base W).mem_crossingsAt_strandSucc j, (base W).outgoingSlot_strandSucc j⟩
      · exact ⟨_, (base W).mem_crossingsAt_strand j, (base W).outgoingSlot_strand j⟩
    have h1 := (base W).edgePair_closure_outgoingSlot hp
    rw [BraidWord.crossing_closure, BraidWord.crossing_closure, h] at h1
    have h2 := (crossingSlotEquiv _).injective h1
    rw [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hp' := (base W).nextCrossing_mem_crossingsAt_iff.2 hp
    rw [hentry, hentry]
    dsimp only
    unfold BraidWord.incomingSlot BraidWord.outgoingSlot
    rw [slots_in _ _ _ ((base W).mem_crossingsAt.1 hp'), slots_out _ _ _
      ((base W).mem_crossingsAt.1 hp), lev_next W lev hG hc p hp]
  have hov : ∀ j : Fin (base W).length,
      (base W).closure.overPair j = (entry (fullData W lev) j).1 := by
    intro j
    rw [BraidWord.overPair_closure, hentry]
  have hall : ∀ (j j' : Fin (base W).length) (k k' : Fin 4),
      (base W).closure.edgePair.val (crossingSlotEquiv _ (j, k)) = crossingSlotEquiv _ (j', k') →
      (entry (fullData W lev) j').2 k' = !(entry (fullData W lev) j).2 k := by
    intro j j' k k' h
    by_cases hk : k = 1 ∨ k = 2
    · exact hout j j' k k' hk h
    · have ho := (base W).closure.orientation_edgePair (crossingSlotEquiv _ (j, k))
      rw [h, BraidWord.orientation_closure, BraidWord.orientation_closure, decide_eq_false hk] at ho
      have hk' : k' = 1 ∨ k' = 2 := by simpa using ho
      have := hout j' j k' k hk' ((base W).closure.edgePair.apply_eq_of_apply_eq h)
      rw [this]; simp
  exact ⟨by rw [length_fullData]; exact hlen.symm, (base W).halfEdge_closure, hov, hall⟩

end Base

theorem entry_append (L L' : List Datum) (x : Datum) : entry (L ++ x :: L') L.length = x := by
  simp [entry]

theorem ori_resolveHooks (W : TangleWord m) : ∀ (lev : ℕ → Fin m → Bool) (D : Code)
    (pre : List Datum), Good W lev → Ori D (pre ++ fullData W lev) →
    Ori (resolveHooks W pre.length D) (pre ++ keptData W lev) := by
  induction W with
  | nil => intro lev D pre _ h; exact h
  | cons x W ih =>
    intro lev D pre hG h
    have h1 := ih (fun j => lev (j + 1)) D (pre ++ [datum x (lev 0) (lev 1)]) hG.2
      (by rw [List.append_assoc]; exact h)
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h1
    cases x with
    | cross i ε => exact h1
    | hook i =>
      have hlt : pre.length < (resolveHooks W (pre.length + 1) D).1 := by
        rw [← h1.len]; simp
      have h2 := h1.resolve hlt (by rw [entry_append]; rfl) (by
        rw [entry_append]
        obtain ⟨h₀, h₁, -⟩ := hG.1
        intro k
        have e₀ : lev 0 (strand i) = !lev 0 (strandSucc i) := Bool.eq_not.2 h₀
        have e₁ : lev 1 (strand i) = !lev 1 (strandSucc i) := Bool.eq_not.2 h₁
        have s0 : slotSmoothing false 0 = 3 := by decide
        have s1 : slotSmoothing false 1 = 2 := by decide
        have s2 : slotSmoothing false 2 = 1 := by decide
        have s3 : slotSmoothing false 3 = 0 := by decide
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, s0, s1, s2, s3] <;>
          simp [datum, slots, Piece.base, e₀, e₁])
      rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self] at h2
      exact h2

theorem keptData_opposite (W : TangleWord m) : ∀ (lev : ℕ → Fin m → Bool), Good W lev →
    ∀ x ∈ keptData W lev, ∀ k, x.2 (oppositeCrossingSlot k) = !x.2 k := by
  induction W with
  | nil => intro lev _ x hx; simp [keptData] at hx
  | cons y W ih =>
    intro lev hG x hx
    cases y with
    | hook i => exact ih _ hG.2 x hx
    | cross i ε =>
      rw [keptData, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have h : lev 1 = lev 0 ∘ transposition i := hG.1
        intro k
        rw [oppositeCrossingSlot_apply]
        fin_cases k <;> simp [datum, slots, Piece.base, h]
      · exact ih _ hG.2 x hx

theorem entry_mem {L : List Datum} {j : ℕ} (h : j < L.length) : entry L j ∈ L := by
  simp [entry, h]

/-- **Directions give an oriented diagram.** If the strands of the word `W` have directions that
close up, then the closure of `W` has an orientation, and its writhe is the sum of the signs. -/
theorem exists_oriented {W : TangleWord m} {o : Fin m → Bool} {z : ℤ} (h : Path W o o z) :
    ∃ D : OrientedPDCode (closureCode W).1, D.toPDCode = (closureCode W).2 ∧ D.writhe = z := by
  obtain ⟨lev, h0, h1, hG, hz⟩ := h.exists_levels
  have hO := ori_resolveHooks W lev _ [] hG (ori_braidCode W lev hG (h1.trans h0.symm))
  change Ori (closureCode W) (keptData W lev) at hO
  have hhalf : ∀ x, (closureCode W).2.halfEdge x = x := by intro x; rw [hO.half]; rfl
  refine ⟨{ toPDCode := (closureCode W).2
            orientation := fun x => (entry (keptData W lev) ((crossingSlotEquiv _).symm x).1).2
              ((crossingSlotEquiv _).symm x).2
            orientation_edgePair := ?_
            orientation_oppositeCrossingSlot := ?_
            crossinglessComponents :=
              Multiset.replicate (closureCode W).2.crossinglessComponentCount true
            card_crossinglessComponents := Multiset.card_replicate _ _ }, rfl, ?_⟩
  · intro x
    obtain ⟨⟨j, k⟩, rfl⟩ := (crossingSlotEquiv _).surjective x
    obtain ⟨⟨j', k'⟩, h'⟩ := (crossingSlotEquiv _).surjective
      ((closureCode W).2.edgePair.val (crossingSlotEquiv _ (j, k)))
    rw [← h', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hO.edge j j' k k' h'.symm
  · intro j k
    rw [hhalf, hhalf, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact keptData_opposite W lev hG _ (entry_mem (by rw [hO.len]; exact j.2)) k
  · rw [OrientedPDCode.writhe_def, ← hz]
    have hsum : ((keptData W lev).map dataSign).sum =
        ∑ j : Fin (closureCode W).1, dataSign (entry (keptData W lev) j) := by
      have hl := hO.len
      rw [← Fin.sum_univ_fun_getElem]
      refine Fintype.sum_equiv (finCongr hl) _ _ fun j => ?_
      congr 1
      simp [entry]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [OrientedPDCode.crossingSign_def]
    simp only [crossing_apply, hhalf, Equiv.symm_apply_apply, dataSign, hO.ov j]

end PaperB
