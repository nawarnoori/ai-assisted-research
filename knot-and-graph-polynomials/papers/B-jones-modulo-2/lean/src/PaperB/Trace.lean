import PaperB.Tangle

/-!
# The Kauffman bracket of a closed word in crossings and hooks is a Markov trace
-/

open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb TauCeti.BraidGroup

namespace PaperB

variable {m : ℕ}

section Cast

variable (w w' : BraidWord m) (hl : w.length = w'.length)
  (hi : ∀ j : Fin w.length, w[j.1].1 = (w'[j.1]'(hl ▸ j.2)).1)

include hi

theorem edge_out_cast (p : Fin m) {j : Fin w.length} (hj : j ∈ w.crossingsAt p) :
    w'.closure.edgePair.val (crossingSlotEquiv _ (Fin.cast hl j, w.outgoingSlot j p)) =
      crossingSlotEquiv _ (Fin.cast hl (w.nextCrossing p j),
        w.incomingSlot (w.nextCrossing p j) p) := by
  have hj' : Fin.cast hl j ∈ w'.crossingsAt p := by
    rw [crossingsAt_cast w w' hl hi p]; exact List.mem_map_of_mem hj
  have h := w'.edgePair_closure_outgoingSlot hj'
  rw [BraidWord.crossing_closure, BraidWord.crossing_closure, nextCrossing_cast w w' hl hi p hj,
    outgoingSlot_cast w w' hl hi, incomingSlot_cast w w' hl hi] at h
  exact h

theorem edge_cast_out {j j' : Fin w.length} {k k' : Fin 4} (hk : k = 1 ∨ k = 2)
    (h : w.closure.edgePair.val (crossingSlotEquiv _ (j, k)) = crossingSlotEquiv _ (j', k')) :
    w'.closure.edgePair.val (crossingSlotEquiv _ (Fin.cast hl j, k)) =
      crossingSlotEquiv _ (Fin.cast hl j', k') := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, j ∈ w.crossingsAt p ∧ w.outgoingSlot j p = k := by
    rcases hk with rfl | rfl
    · exact ⟨_, w.mem_crossingsAt_strandSucc j, w.outgoingSlot_strandSucc j⟩
    · exact ⟨_, w.mem_crossingsAt_strand j, w.outgoingSlot_strand j⟩
  rw [edge_out_cast w w' hl hi p hp]
  have h1 := w.edgePair_closure_outgoingSlot hp
  rw [BraidWord.crossing_closure, BraidWord.crossing_closure, h] at h1
  have h2 := (crossingSlotEquiv _).injective h1
  rw [Prod.mk.injEq] at h2
  rw [h2.1, h2.2]

theorem edge_cast {j j' : Fin w.length} {k k' : Fin 4}
    (h : w.closure.edgePair.val (crossingSlotEquiv _ (j, k)) = crossingSlotEquiv _ (j', k')) :
    w'.closure.edgePair.val (crossingSlotEquiv _ (Fin.cast hl j, k)) =
      crossingSlotEquiv _ (Fin.cast hl j', k') := by
  by_cases hk : k = 1 ∨ k = 2
  · exact edge_cast_out w w' hl hi hk h
  · have ho := w.closure.orientation_edgePair (crossingSlotEquiv _ (j, k))
    rw [h, BraidWord.orientation_closure, BraidWord.orientation_closure, decide_eq_false hk] at ho
    have hk' : k' = 1 ∨ k' = 2 := by simpa using ho
    exact w'.closure.edgePair.apply_eq_of_apply_eq
      (edge_cast_out w w' hl hi hk' (w.closure.edgePair.apply_eq_of_apply_eq h))

end Cast

/-- Changing the sign of one letter changes the crossing of that letter. -/
theorem flipAt_braidCode (pre suf : BraidWord m) (i : Fin (m - 1)) :
    flipAt pre.length (braidCode (pre ++ (i, 1) :: suf)) = braidCode (pre ++ (i, -1) :: suf) := by
  have hl : (pre ++ (i, (1 : ℤˣ)) :: suf).length = (pre ++ (i, (-1 : ℤˣ)) :: suf).length := by simp
  have hp : pre.length < (pre ++ (i, (1 : ℤˣ)) :: suf).length := by simp
  have hi : ∀ j : Fin (pre ++ (i, (1 : ℤˣ)) :: suf).length,
      (pre ++ (i, (1 : ℤˣ)) :: suf)[j.1].1 =
        ((pre ++ (i, (-1 : ℤˣ)) :: suf)[j.1]'(hl ▸ j.2)).1 := by
    intro j
    rcases lt_trichotomy j.1 pre.length with h | h | h
    · rw [List.getElem_append_left h, List.getElem_append_left h]
    · simp [h]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
      simp only [hr]
      simp [List.getElem_append_right, add_assoc]
  rw [braidCode, flipAt_of_lt _ hp]
  refine code_eq hl _ _ ?_ ?_ ?_ ?_ ?_
  · rw [changeCrossing_halfEdge]; exact BraidWord.halfEdge_closure _
  · exact BraidWord.halfEdge_closure _
  · intro j j' k k' h
    rw [changeCrossing_edgePair] at h
    exact edge_cast _ _ hl hi h
  · rw [changeCrossing_crossinglessComponentCount, BraidWord.crossinglessComponentCount_closure,
      BraidWord.crossinglessComponentCount_closure]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [crossingsAt_cast _ _ hl hi p, List.map_eq_nil_iff]
  · intro j
    by_cases hj : j = ⟨pre.length, hp⟩
    · subst hj
      rw [changeCrossing_overPair_self, BraidWord.overPair_closure, BraidWord.overPair_closure]
      simp
    · rw [changeCrossing_overPair_of_ne _ _ hj, BraidWord.overPair_closure,
        BraidWord.overPair_closure]
      have hj' : j.1 ≠ pre.length := fun e => hj (Fin.ext e)
      congr 2
      simp only [Fin.val_cast]
      rcases lt_or_gt_of_ne hj' with h | h
      · rw [List.getElem_append_left h, List.getElem_append_left h]
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
        simp only [hr]
        simp [List.getElem_append_right, add_assoc]

section Trace

variable {R : Type*} [CommRing R] (a : Rˣ)

/-- The Kauffman bracket of a diagram. -/
noncomputable def bracket (D : Code) : R := D.2.kauffmanBracket a

theorem bracket_resolveAt {p : ℕ} {D : Code} (h : p < D.1) :
    (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) * bracket a (resolveAt p D) =
      ((a⁻¹ : Rˣ) : R) * bracket a D - a * bracket a (flipAt p D) := by
  obtain ⟨n, D⟩ := D
  obtain _ | n := n
  · exact absurd h (Nat.not_lt_zero _)
  rw [resolveAt_succ D h, flipAt_of_lt D h]
  exact bracket_resolve_false a D _

/-- The element of the Temperley-Lieb algebra of a letter. -/
noncomputable def pieceTL : Piece m → TemperleyLieb R (jonesDelta a) m
  | .cross i ε => (jones m a (sigma i ^ (ε : ℤ)) : TemperleyLieb R (jonesDelta a) m)
  | .hook i => e (jonesDelta a) i

/-- The element of the Temperley-Lieb algebra of a word. -/
noncomputable def wordTL (W : TangleWord m) : TemperleyLieb R (jonesDelta a) m :=
  (W.map (pieceTL a)).prod

theorem jones_pos (i : Fin (m - 1)) :
    (jones m a (sigma i ^ ((1 : ℤˣ) : ℤ)) : TemperleyLieb R (jonesDelta a) m) =
      (a : R) • 1 + ((a⁻¹ : Rˣ) : R) • e (jonesDelta a) i := by
  rw [Units.val_one, zpow_one, jones_sigma, jonesUnit_val, crossing_def]

theorem jones_neg (i : Fin (m - 1)) :
    (jones m a (sigma i ^ ((-1 : ℤˣ) : ℤ)) : TemperleyLieb R (jonesDelta a) m) =
      ((a⁻¹ : Rˣ) : R) • 1 + (a : R) • e (jonesDelta a) i := by
  rw [Units.val_neg, Units.val_one, zpow_neg_one, map_inv, jones_sigma, jonesUnit_inv_val,
    crossing_def]

/-- The Markov trace of the Temperley-Lieb algebra, with loop value `-(a² + a⁻²)`. -/
noncomputable abbrev tr : TemperleyLieb R (jonesDelta a) m →ₗ[R] R :=
  markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)

theorem bracket_braidCode {n : ℕ} (w : BraidWord (n + 1)) :
    jonesDelta a * bracket a (braidCode w) =
      tr a (jones (n + 1) a w.toBraid : TemperleyLieb R (jonesDelta a) (n + 1)) := by
  have h := BraidWord.jonesTrace_toBraid a w
  rw [MarkovBraid.jonesTrace_def, OrientedPDCode.normalizedKauffmanBracket_def,
    BraidWord.writhe_closure, mul_left_comm] at h
  exact ((Units.mul_right_inj _).1 h).symm

theorem bracket_resolveHooks (hreg : IsLeftRegular (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2)) {n : ℕ}
    (W : TangleWord (n + 1)) : ∀ pre : BraidWord (n + 1),
    jonesDelta a * bracket a (resolveHooks W pre.length (braidCode (pre ++ base W))) =
      tr a ((jones (n + 1) a pre.toBraid : TemperleyLieb R (jonesDelta a) (n + 1)) *
        wordTL a W) := by
  induction W with
  | nil =>
    intro pre
    rw [resolveHooks, base, List.map_nil, List.append_nil, bracket_braidCode, wordTL, List.map_nil,
      List.prod_nil, mul_one]
  | cons x W ih =>
    intro pre
    have step : ∀ (i : Fin (n + 1 - 1)) (ε : ℤˣ),
        jonesDelta a * bracket a (resolveHooks W (pre.length + 1)
          (braidCode (pre ++ (i, ε) :: base W))) =
        tr a ((jones (n + 1) a pre.toBraid : TemperleyLieb R (jonesDelta a) (n + 1)) *
          ((jones (n + 1) a (sigma i ^ (ε : ℤ)) :
            TemperleyLieb R (jonesDelta a) (n + 1)) * wordTL a W)) := by
      intro i ε
      have h := ih (pre ++ ([(i, ε)] : BraidWord (n + 1)))
      rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
        BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, map_mul (jones (n + 1) a),
        Units.val_mul, mul_assoc] at h
      exact h
    cases x with
    | cross i ε => exact step i ε
    | hook i =>
      have hlen : (braidCode (pre ++ (i, 1) :: base W)).1 = (pre.length + 1) + W.length := by
        simp [braidCode, base]; omega
      have hk : pre.length < (resolveHooks W (pre.length + 1)
          (braidCode (pre ++ (i, 1) :: base W))).1 := by
        rw [fst_resolveHooks W _ _ hlen]; omega
      have h1 := bracket_resolveAt a hk
      rw [flipAt_resolveHooks W _ _ (Nat.lt_succ_self _) hlen, flipAt_braidCode] at h1
      have h2 := step i 1
      have h3 := step i (-1)
      rw [jones_pos, add_mul, mul_add, map_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
      rw [jones_neg, add_mul, mul_add, map_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
      apply hreg
      change (_ * _ : R) = _ * _
      have h4 : wordTL a (Piece.hook i :: W) = e (jonesDelta a) i * wordTL a W := by
        simp [wordTL, pieceTL]
      rw [h4, resolveHooks]
      change _ * (jonesDelta a * bracket a (resolveAt pre.length (resolveHooks W (pre.length + 1)
        (braidCode (pre ++ (i, 1) :: base W))))) = _
      have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
      linear_combination jonesDelta a * h1 + ((a⁻¹ : Rˣ) : R) * h2 - (a : R) * h3

/-- **The bracket of a closed word in crossings and hooks.** -/
theorem bracket_closureCode (hreg : IsLeftRegular (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2)) {n : ℕ}
    (W : TangleWord (n + 1)) :
    jonesDelta a * bracket a (closureCode W) = tr a (wordTL a W) := by
  have h := bracket_resolveHooks a hreg W []
  rw [BraidWord.toBraid_nil, map_one, Units.val_one, one_mul, List.nil_append] at h
  exact h

end Trace

end PaperB
