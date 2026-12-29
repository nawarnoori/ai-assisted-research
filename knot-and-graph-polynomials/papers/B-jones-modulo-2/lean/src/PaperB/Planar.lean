import PaperB.Tangle
import TauCeti.KnotTheory.BraidWord.Equivalence
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
import TauCeti.KnotTheory.PDCode.ClaspInsertion.Planar

/-!
# Closed words in crossings and hooks are planar diagrams

A PD code need not come from a diagram in the plane. Here it is shown that the codes in use do.
The Reidemeister moves keep planarity. The closure of `w⁻¹ w` is planar, because it is related to
the diagram without crossings. The closure of `w` is obtained from it by smoothing the crossings of
`w⁻¹` vertically, and smoothing keeps planarity.
-/

open TauCeti TauCeti.PDCode TauCeti.BraidGroup

namespace PaperB

theorem planar_congr {n : ℕ} {D D' : PDCode n} (h1 : D.halfEdge = D'.halfEdge)
    (h2 : D.edgePair = D'.edgePair) : D.IsPlanar ↔ D'.IsPlanar := by
  have : D.toPermutationTriple = D'.toPermutationTriple :=
    PermutationTriple.ext_of_two (by simp [crossingRotation_def, h1]) (by simp [h2])
  rw [isPlanar_def, isPlanar_def, this]

theorem planar_adjoinCircle {n : ℕ} (D : PDCode n) : D.adjoinCircle.IsPlanar ↔ D.IsPlanar :=
  planar_congr (by simp) (by simp)

theorem planar_of_move {x y : Σ n, OrientedPDCode n} (h : OrientedPDCode.IsReidemeisterMove x y) :
    x.2.toPDCode.IsPlanar ↔ y.2.toPDCode.IsPlanar := by
  cases h with
  | relabel D half cross => simp
  | rotateCrossing D i => simp
  | reidemeisterOne D h b => simp
  | adjoinKink D o b => simp [planar_adjoinCircle]
  | insertClasp D p q b hqp hqe hpq => simp [hpq]
  | insertCircleClasp D p o b => simp [planar_adjoinCircle]
  | adjoinTwoCircleClasp D o₁ o₂ b => simp [planar_adjoinCircle]
  | reidemeisterThree D c h =>
    simp only [OrientedPDCode.toPDCode_reidemeisterThree]
    exact (isPlanar_reidemeisterThree_iff _ c h.arcs).symm

theorem planar_of_equiv {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : OrientedPDCode.ReidemeisterEquiv D D') : D.toPDCode.IsPlanar ↔ D'.toPDCode.IsPlanar :=
  iff_of_eq (h.eq_of_isReidemeisterMove (fun x => x.2.toPDCode.IsPlanar)
    fun _ _ hm => propext (planar_of_move hm))

variable {m : ℕ}

/-- Smoothing the first crossing of a closed braid vertically removes the first letter. -/
theorem resolve_first (v : BraidWord m) (i : Fin (m - 1)) (ε : ℤˣ) :
    v.closure.edgePair = ((BraidWord.closure ((i, ε) :: v)).toPDCode.resolveCrossing 0
      (decide (ε = 1))).edgePair := by
  refine BraidWord.edgePair_closure_eq_of_outgoingSlot v fun j p hj => ?_
  have h1 := v.edgePair_closure_outgoingSlot hj
  rw [BraidWord.crossing_closure, BraidWord.crossing_closure] at h1
  rw [h1]
  symm
  have hv : v.crossingsAt p ≠ [] := List.ne_nil_of_mem hj
  have hb : (bif decide (ε = 1) then (BraidWord.closure ((i, ε) :: v)).overPair 0
      else !(BraidWord.closure ((i, ε) :: v)).overPair 0) = true := by
    rw [BraidWord.overPair_closure]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine resolve_edge _ 0 _ true hb ?_
  simp only [Fin.zero_succAbove]
  have h2 := BraidWord.edgePair_closure_cons_of_mem v i ε hj
  by_cases hc : (p = strand i ∨ p = strandSucc i) ∧ v.nextCrossing p j = (v.crossingsAt p).head hv
  · rw [if_pos hc] at h2
    refine .inr (.inl ⟨_, h2, ?_⟩)
    have h3 := BraidWord.edgePair_closure_cons_outgoingSlot_zero v i ε hc.1 hv
    have h4 : slotSmoothing true (BraidWord.incomingSlot ((i, ε) :: v) 0 p) =
        BraidWord.outgoingSlot ((i, ε) :: v) 0 p := by
      unfold BraidWord.incomingSlot BraidWord.outgoingSlot
      split_ifs <;> decide
    rw [h4, hc.2]
    exact h3
  · rw [if_neg hc] at h2
    exact .inl h2

theorem planar_of_cons (v : BraidWord m) (i : Fin (m - 1)) (ε : ℤˣ)
    (h : (BraidWord.closure ((i, ε) :: v)).toPDCode.IsPlanar) : v.closure.toPDCode.IsPlanar :=
  (planar_congr (by simp) (resolve_first v i ε)).2 (IsPlanar.resolveCrossing _ 0 _ h)

theorem planar_of_append (u v : BraidWord m)
    (h : (BraidWord.closure (u ++ v)).toPDCode.IsPlanar) : v.closure.toPDCode.IsPlanar := by
  induction u with
  | nil => exact h
  | cons x u ih => exact ih (planar_of_cons (u ++ v) x.1 x.2 h)

/-- **The closure of a braid word is a planar diagram.** -/
theorem planar_closure (w : BraidWord m) : w.closure.toPDCode.IsPlanar := by
  refine planar_of_append (w.reverse.map fun x => (x.1, -x.2)) w ?_
  refine (planar_of_equiv (BraidWord.reidemeisterEquiv_closure_of_toBraid_eq (w' := []) ?_)).2
    (isPlanar_of_zero _)
  rw [BraidWord.toBraid_append, BraidWord.toBraid_reverse_map_neg, inv_mul_cancel,
    BraidWord.toBraid_nil]

theorem planar_resolveAt (p : ℕ) {D : Code} (h : D.2.IsPlanar) : (resolveAt p D).2.IsPlanar := by
  obtain ⟨n, D⟩ := D
  obtain _ | n := n
  · exact h
  · by_cases hp : p < n + 1
    · rw [resolveAt_succ D hp]; exact IsPlanar.resolveCrossing _ _ _ h
    · rw [resolveAt, dif_neg hp]; exact h

theorem planar_resolveHooks (W : TangleWord m) : ∀ (k : ℕ) (D : Code), D.2.IsPlanar →
    (resolveHooks W k D).2.IsPlanar := by
  induction W with
  | nil => intro k D h; exact h
  | cons x W ih =>
    intro k D h
    cases x with
    | cross i ε => exact ih _ _ h
    | hook i => exact planar_resolveAt k (ih _ _ h)

/-- **The closure of a word in crossings and hooks is a planar diagram.** -/
theorem planar_closureCode (W : TangleWord m) : (closureCode W).2.IsPlanar :=
  planar_resolveHooks W 0 _ (planar_closure _)

end PaperB
