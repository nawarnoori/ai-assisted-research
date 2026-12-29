import PaperB.Resolve
import TauCeti.KnotTheory.BraidWord.Jones

/-!
# Closed braid diagrams with cups and caps

A `TangleWord` is a word whose letters are crossings `σ_i ^ ε` and hooks `e_i` (a cup and a cap on
the strands `i, i + 1`). Its closure is a diagram without an orientation, `closureCode`. It is the
closure of the braid word in which every hook is replaced by a crossing `σ_i`, and in which these
crossings are then smoothed in the horizontal way.

The main result `bracket_closureCode` says that the Kauffman bracket of the closure is, up to
the loop value, the Markov trace of the product of the letters in the Temperley-Lieb algebra.
-/

open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb TauCeti.BraidGroup

namespace PaperB

/-- A diagram with any number of crossings. -/
abbrev Code := Σ n, PDCode n

/-- Smooth the crossing number `p` in the way that has the coefficient `a⁻¹`. -/
def resolveAt (p : ℕ) : Code → Code
  | ⟨0, D⟩ => ⟨0, D⟩
  | ⟨n + 1, D⟩ => if h : p < n + 1 then ⟨n, D.resolveCrossing ⟨p, h⟩ false⟩ else ⟨n + 1, D⟩

/-- Change over- and under-strand at the crossing number `p`. -/
def flipAt (p : ℕ) : Code → Code
  | ⟨n, D⟩ => if h : p < n then ⟨n, D.changeCrossing ⟨p, h⟩⟩ else ⟨n, D⟩

@[simp] theorem resolveAt_succ {n p : ℕ} (D : PDCode (n + 1)) (h : p < n + 1) :
    resolveAt p ⟨n + 1, D⟩ = ⟨n, D.resolveCrossing ⟨p, h⟩ false⟩ := by
  simp [resolveAt, h]

@[simp] theorem flipAt_of_lt {n p : ℕ} (D : PDCode n) (h : p < n) :
    flipAt p ⟨n, D⟩ = ⟨n, D.changeCrossing ⟨p, h⟩⟩ := by
  simp [flipAt, h]

theorem fst_resolveAt {p : ℕ} {D : Code} (h : p < D.1) : (resolveAt p D).1 + 1 = D.1 := by
  obtain ⟨n, D⟩ := D
  obtain _ | n := n
  · exact absurd h (Nat.not_lt_zero _)
  · rw [resolveAt_succ D h]

theorem flipAt_resolveAt {p q : ℕ} (hpq : p < q) {D : Code} (hq : q < D.1) :
    flipAt p (resolveAt q D) = resolveAt q (flipAt p D) := by
  obtain ⟨n, D⟩ := D
  obtain _ | n := n
  · exact absurd hq (Nat.not_lt_zero _)
  have hq' : q < n + 1 := hq
  have hp : p < n := by omega
  rw [resolveAt_succ D hq, flipAt_of_lt _ hp, flipAt_of_lt _ (by omega : p < n + 1),
    resolveAt_succ _ hq, ← resolve_changeCrossing]
  congr 3
  ext
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hpq)]
  rfl

section Words

variable {m : ℕ}

/-- The letters: crossings and hooks. -/
inductive Piece (m : ℕ)
  /-- The crossing `σ_i ^ ε`. -/
  | cross (i : Fin (m - 1)) (ε : ℤˣ)
  /-- The cup and the cap `e_i`. -/
  | hook (i : Fin (m - 1))

/-- A word in crossings and hooks. -/
abbrev TangleWord (m : ℕ) := List (Piece m)

/-- The crossing that stands for a letter. -/
def Piece.base : Piece m → Fin (m - 1) × ℤˣ
  | .cross i ε => (i, ε)
  | .hook i => (i, 1)

/-- The braid word in which a hook is replaced by a crossing. -/
def base (W : TangleWord m) : BraidWord m := W.map Piece.base

/-- Smooth the crossings that stand for hooks. The first letter has the number `k`. -/
def resolveHooks : TangleWord m → ℕ → Code → Code
  | [], _, D => D
  | .cross _ _ :: W, k, D => resolveHooks W (k + 1) D
  | .hook _ :: W, k, D => resolveAt k (resolveHooks W (k + 1) D)

/-- The closure of a braid word, without its orientation. -/
def braidCode (w : BraidWord m) : Code := ⟨w.length, w.closure.toPDCode⟩

/-- The closure of a word in crossings and hooks. -/
def closureCode (W : TangleWord m) : Code := resolveHooks W 0 (braidCode (base W))

/-- The number of crossings of a word. -/
def crossings : TangleWord m → ℕ
  | [] => 0
  | .cross _ _ :: W => crossings W + 1
  | .hook _ :: W => crossings W

theorem fst_resolveHooks (W : TangleWord m) : ∀ (k : ℕ) (D : Code), D.1 = k + W.length →
    (resolveHooks W k D).1 = k + crossings W := by
  induction W with
  | nil => intro k D h; exact h
  | cons x W ih =>
    intro k D h
    rw [List.length_cons] at h
    have h1 := ih (k + 1) D (by omega)
    cases x with
    | cross i ε => rw [resolveHooks, h1, crossings]; omega
    | hook i =>
      have h2 := fst_resolveAt (p := k) (D := resolveHooks W (k + 1) D) (by omega)
      rw [resolveHooks, crossings]; omega

theorem flipAt_resolveHooks (W : TangleWord m) {p : ℕ} : ∀ (k : ℕ) (D : Code), p < k →
    D.1 = k + W.length → flipAt p (resolveHooks W k D) = resolveHooks W k (flipAt p D) := by
  induction W with
  | nil => intro k D _ _; rfl
  | cons x W ih =>
    intro k D hp h
    rw [List.length_cons] at h
    have h1 := ih (k + 1) D (by omega) (by omega)
    cases x with
    | cross i ε => exact h1
    | hook i =>
      rw [resolveHooks, resolveHooks, ← h1, flipAt_resolveAt hp]
      rw [fst_resolveHooks W (k + 1) D (by omega)]; omega

/-! ### Changing one letter of a braid word -/

theorem code_eq {n n' : ℕ} (h : n = n') (D : PDCode n) (D' : PDCode n')
    (h1 : D.halfEdge = 1) (h1' : D'.halfEdge = 1)
    (h2 : ∀ (j j' : Fin n) (k k' : Fin 4),
      D.edgePair.val (crossingSlotEquiv n (j, k)) = crossingSlotEquiv n (j', k') →
      D'.edgePair.val (crossingSlotEquiv n' (Fin.cast h j, k)) =
        crossingSlotEquiv n' (Fin.cast h j', k'))
    (h3 : D.crossinglessComponentCount = D'.crossinglessComponentCount)
    (h4 : ∀ j, D.overPair j = D'.overPair (Fin.cast h j)) : (⟨n, D⟩ : Code) = ⟨n', D'⟩ := by
  subst h
  congr 1
  refine PDCode.ext (h1.trans h1'.symm) (Subtype.ext (Equiv.ext fun x => ?_)) h3 (funext h4)
  obtain ⟨⟨j, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  obtain ⟨⟨j', k'⟩, h⟩ := (crossingSlotEquiv n).surjective
    (D.edgePair.val (crossingSlotEquiv n (j, k)))
  rw [← h]
  exact (h2 j j' k k' h.symm).symm

section Cast

variable (w w' : BraidWord m) (hl : w.length = w'.length)
  (hi : ∀ j : Fin w.length, w[j.1].1 = (w'[j.1]'(hl ▸ j.2)).1)

include hi

theorem crossingsAt_cast (p : Fin m) :
    w'.crossingsAt p = (w.crossingsAt p).map (Fin.cast hl) := by
  refine List.SortedLT.eq_of_mem_iff (w'.sortedLT_crossingsAt p) ?_ fun k => ?_
  · have : StrictMono (Fin.cast hl) := fun _ _ h => h
    exact this.sortedLT_listMap.2 (w.sortedLT_crossingsAt p)
  · rw [List.mem_map]
    constructor
    · intro h
      refine ⟨Fin.cast hl.symm k, ?_, rfl⟩
      rw [BraidWord.mem_crossingsAt] at h ⊢
      have := hi (Fin.cast hl.symm k)
      simp only [Fin.val_cast] at this ⊢
      rw [this]; exact h
    · rintro ⟨j, h, rfl⟩
      rw [BraidWord.mem_crossingsAt] at h ⊢
      simp only [Fin.val_cast]
      rw [← hi j]; exact h

theorem nextCrossing_cast (p : Fin m) {j : Fin w.length} (hj : j ∈ w.crossingsAt p) :
    w'.nextCrossing p (Fin.cast hl j) = Fin.cast hl (w.nextCrossing p j) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hj
  have hc := crossingsAt_cast w w' hl hi p
  have hlen : (w'.crossingsAt p).length = (w.crossingsAt p).length := by rw [hc, List.length_map]
  have h1 := w'.nextCrossing_apply_getElem p k (by omega)
  have e : ∀ (r : ℕ) (hr : r < (w.crossingsAt p).length),
      (w'.crossingsAt p)[r]'(by omega) = Fin.cast hl (w.crossingsAt p)[r] := by
    intro r hr; simp [hc]
  rw [w.nextCrossing_apply_getElem p k hk, ← e k hk, h1, ← e _ (Nat.mod_lt _ (by omega))]
  congr 1
  rw [hlen]

theorem incomingSlot_cast (p : Fin m) (j : Fin w.length) :
    w'.incomingSlot (Fin.cast hl j) p = w.incomingSlot j p := by
  unfold BraidWord.incomingSlot
  rw [hi j]; rfl

theorem outgoingSlot_cast (p : Fin m) (j : Fin w.length) :
    w'.outgoingSlot (Fin.cast hl j) p = w.outgoingSlot j p := by
  unfold BraidWord.outgoingSlot
  rw [hi j]; rfl

end Cast

end Words

end PaperB
