import Mathlib
import TauCeti.KnotTheory.PDCode.VertexResolution
import TauCeti.KnotTheory.PDCode.ChangeCrossing

/-!
# Smoothing one crossing: where the arcs go

A diagram is given by a PD code. Smoothing the crossing `c` joins the arcs that end at `c`. The
arcs of the smoothed diagram depend only on the arcs of the diagram and on the pairing of the four
slots of `c`. This file states that in a form that is easy to use, and derives two consequences:
changing over- and under-strand at `c` exchanges the two smoothings, and a choice of directions
on the arcs is inherited when the smoothing at `c` respects it.
-/

open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb

namespace PaperB

variable {n : ℕ}

theorem exists_crossing (D : PDCode n) (h : Fin (4 * n)) : ∃ j k, h = D.crossing j k := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨j, l⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  exact ⟨j, l, (D.crossing_apply j l).symm⟩

/-- The arc of `D` that starts at a crossing different from `c`, followed through the smoothing of
`c`: it meets `c` never, once or twice. -/
theorem follow_arc (D : PDCode (n + 1)) (c : Fin (n + 1)) (b : Bool) (i : Fin n) (k : Fin 4) :
    ∃ (j : Fin n) (l : Fin 4),
      D.edgePair.val (D.crossing (c.succAbove i) k) = D.crossing (c.succAbove j) l ∨
      (∃ m, D.edgePair.val (D.crossing (c.succAbove i) k) = D.crossing c m ∧
        D.edgePair.val (D.crossing c (slotSmoothing b m)) = D.crossing (c.succAbove j) l) ∨
      ∃ m m', D.edgePair.val (D.crossing (c.succAbove i) k) = D.crossing c m ∧
        D.edgePair.val (D.crossing c (slotSmoothing b m)) = D.crossing c m' ∧
        D.edgePair.val (D.crossing c (slotSmoothing b m')) = D.crossing (c.succAbove j) l := by
  obtain ⟨j₁, l₁, h₁⟩ := exists_crossing D (D.edgePair.val (D.crossing (c.succAbove i) k))
  by_cases hj₁ : j₁ = c
  · subst hj₁
    obtain ⟨j₂, l₂, h₂⟩ := exists_crossing D (D.edgePair.val (D.crossing j₁ (slotSmoothing b l₁)))
    by_cases hj₂ : j₂ = j₁
    · subst hj₂
      obtain ⟨j₃, l₃, h₃⟩ := exists_crossing D (D.edgePair.val (D.crossing j₂ (slotSmoothing b l₂)))
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (D.crossing_ne_of_slotSmoothing_twice j₂ h₁ h₂ h₃)
      exact ⟨j, l₃, .inr (.inr ⟨l₁, l₂, h₁, h₂, h₃⟩)⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj₂
      exact ⟨j, l₂, .inr (.inl ⟨l₁, h₁, h₂⟩)⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj₁
    exact ⟨j, l₁, .inl h₁⟩

/-- The arc of the smoothed diagram is the followed arc. -/
theorem resolve_edge (D : PDCode (n + 1)) (c : Fin (n + 1)) (t b : Bool)
    (hb : (bif t then D.overPair c else !D.overPair c) = b) {i j : Fin n} {k l : Fin 4}
    (h : D.edgePair.val (D.crossing (c.succAbove i) k) = D.crossing (c.succAbove j) l ∨
      (∃ m, D.edgePair.val (D.crossing (c.succAbove i) k) = D.crossing c m ∧
        D.edgePair.val (D.crossing c (slotSmoothing b m)) = D.crossing (c.succAbove j) l) ∨
      ∃ m m', D.edgePair.val (D.crossing (c.succAbove i) k) = D.crossing c m ∧
        D.edgePair.val (D.crossing c (slotSmoothing b m)) = D.crossing c m' ∧
        D.edgePair.val (D.crossing c (slotSmoothing b m')) = D.crossing (c.succAbove j) l) :
    (D.resolveCrossing c t).edgePair.val (crossingSlotEquiv n (i, k)) =
      crossingSlotEquiv n (j, l) := by
  subst hb
  rcases h with h | ⟨m, h₁, h₂⟩ | ⟨m, m', h₁, h₂, h₃⟩
  · exact D.resolveCrossing_edgePair_val_of_edgePair_val_eq c t h
  · exact D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c t h₁ h₂
  · exact D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice c t h₁ h₂ h₃

/-- The smoothed diagram depends only on the arcs, on the pairing of the slots at `c`, and on the
over-strands at the other crossings. -/
theorem resolve_congr (D D' : PDCode (n + 1)) (c : Fin (n + 1)) (t t' : Bool)
    (h1 : D.halfEdge = D'.halfEdge) (h2 : D.edgePair = D'.edgePair)
    (h3 : D.crossinglessComponentCount = D'.crossinglessComponentCount)
    (h4 : ∀ j, j ≠ c → D.overPair j = D'.overPair j)
    (hb : (bif t then D.overPair c else !D.overPair c) =
      bif t' then D'.overPair c else !D'.overPair c) :
    D.resolveCrossing c t = D'.resolveCrossing c t' := by
  have hc : ∀ j k, D.crossing j k = D'.crossing j k := by
    intro j k; rw [crossing_apply, crossing_apply, h1]
  refine PDCode.ext (by simp) (Subtype.ext (Equiv.ext fun x => ?_)) ?_ ?_
  · obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
    obtain ⟨j, l, h⟩ := follow_arc D c (bif t then D.overPair c else !D.overPair c) i k
    refine (resolve_edge D c t _ rfl h).trans (resolve_edge D' c t' _ hb.symm ?_).symm
    simpa only [hc, h2] using h
  · rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount,
      detachedCircleCount_eq, detachedCircleCount_eq, h3, hb]
    simp only [hc, h2]
  · funext i
    rw [resolveCrossing_overPair, resolveCrossing_overPair, h4 _ (Fin.succAbove_ne c i)]

/-- Changing the crossing `c` exchanges its two smoothings. -/
theorem resolve_changeCrossing_self (D : PDCode (n + 1)) (c : Fin (n + 1)) (t : Bool) :
    (D.changeCrossing c).resolveCrossing c t = D.resolveCrossing c (!t) := by
  refine resolve_congr _ _ c _ _ (by simp) (by simp) (by simp) (fun j hj => by simp [hj]) ?_
  cases t <;> simp

/-- Changing another crossing commutes with smoothing `c`. -/
theorem resolve_changeCrossing (D : PDCode (n + 1)) (c : Fin (n + 1)) (t : Bool) (i : Fin n) :
    (D.changeCrossing (c.succAbove i)).resolveCrossing c t =
      (D.resolveCrossing c t).changeCrossing i := by
  have h : (D.changeCrossing (c.succAbove i)).overPair c = D.overPair c :=
    D.changeCrossing_overPair_of_ne _ (Fin.succAbove_ne c i).symm
  refine PDCode.ext (by simp) (Subtype.ext (Equiv.ext fun x => ?_)) ?_ ?_
  · obtain ⟨⟨i', k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
    obtain ⟨j, l, h'⟩ := follow_arc D c (bif t then D.overPair c else !D.overPair c) i' k
    rw [changeCrossing_edgePair]
    refine (resolve_edge _ c t _ (by rw [h]) ?_).trans (resolve_edge D c t _ rfl h').symm
    simpa only [crossing_changeCrossing, changeCrossing_edgePair] using h'
  · rw [resolveCrossing_crossinglessComponentCount, changeCrossing_crossinglessComponentCount,
      changeCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount,
      detachedCircleCount_eq, detachedCircleCount_eq, h]
    simp only [crossing_changeCrossing, changeCrossing_edgePair]
  · funext j
    rw [resolveCrossing_overPair]
    by_cases hj : j = i
    · subst hj; simp
    · rw [changeCrossing_overPair_of_ne _ _ (fun e => hj (Fin.succAbove_right_injective e)),
        changeCrossing_overPair_of_ne _ _ hj, resolveCrossing_overPair]

/-- The smoothing with coefficient `a⁻¹`, expressed by the bracket of the diagram and of the
diagram with the crossing changed. -/
theorem bracket_resolve_false {R : Type*} [CommRing R] (a : Rˣ) (D : PDCode (n + 1))
    (c : Fin (n + 1)) :
    (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) * (D.resolveCrossing c false).kauffmanBracket a =
      ((a⁻¹ : Rˣ) : R) * D.kauffmanBracket a - a * (D.changeCrossing c).kauffmanBracket a := by
  rw [D.kauffmanBracket_eq_resolveCrossing c a,
    (D.changeCrossing c).kauffmanBracket_eq_resolveCrossing c a, resolve_changeCrossing_self,
    resolve_changeCrossing_self]
  simp only [Bool.not_true, Bool.not_false]
  ring

end PaperB
