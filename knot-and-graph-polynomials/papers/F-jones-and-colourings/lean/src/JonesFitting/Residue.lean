import JonesFitting.Divide
import JonesFitting.SharpLevel

/-!
# The residue for `d = 4`

First the coefficients `f₂` and `f₄` of a raised braid are computed modulo `9` and `3`. Then the result is
carried over to every braid and to every expansion of the Jones polynomial.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ}

theorem red_unit : ∀ z : ZMod 9, red z ≠ 0 → z * z ^ 5 = 1 := by decide
theorem red_sq : ∀ z y : ZMod 9, red z = 1 → 3 * y * z ^ 2 = 3 * y := by decide
theorem red_zero : ∀ z : ZMod 9, red z = 0 → ∃ r, z = 3 * r := by decide
theorem half_nine : ∀ x y : ZMod 9, 2 * x = 2 * y → x = y := by decide
theorem three_red : ∀ x y : ZMod 9, 3 * x = 3 * y → red x = red y := by decide

theorem isUnit_of_red {z : ZMod 9} (h : red z ≠ 0) : IsUnit z := IsUnit.of_mul_eq_one _ (red_unit z h)

theorem Fw_zero_cast (R : Type*) [CommRing R] (w : BraidWord (n + 1)) :
    ((coeff 0 (Fw w) : ℤ) : R) = (MM (toR R (burauInt w))).det := by
  rw [coeff_zero_Fw, Gs_cast, Gs, one_mul]

/-- **The coefficient of `x²` modulo `9`** for a raised braid (Lemma 16.1 of the paper). -/
theorem coeff_two_raised (hn : Even n) (h0 : 0 < n) (w : BraidWord (n + 1)) (hb : Raised w.toBraid)
    (hf : 5 ≤ fx w.toBraid) {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) (γ : Fin 4 → Conj n)
    (hγ : HH γ a = 1) : ∃ L : ZMod 9, red L = QQ w (a 0) (a 1) (a 2) (a 3) ∧
      ((coeff 2 (Fw w) : ℤ) : ZMod 9) = -3 * ((coeff 0 (Fw (prodW γ ++ w)) : ℤ) : ZMod 9) * L ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  choose A hA0 hA1 hAf hAr using fun j =>
    exists_lift_nine w hb (a j) (ha.fix.zero j) (ha.fix.one j) (ha.fix.fixed j)
  have hfix : Fix0 w A := ⟨hA0, hA1, hAf⟩
  -- the reductions modulo `3`
  have hQ : ∀ i j k l, red (QQ w (A i) (A j) (A k) (A l)) = QQ w (a i) (a j) (a k) (a l) := by
    intro i j k l
    rw [QQ_map]; exact QQ_congr w _ _ _ _ _ _ _ _ (hAr i) (hAr j) (hAr k) (hAr l)
  have hH : red (HH γ A).det = 1 := by
    rw [RingHom.map_det, show red.mapMatrix (HH γ A) = HH γ a from ?_, hγ, det_one]
    ext i j
    change red (ht (γ i).1 (γ i).2 (A j)) = ht (γ i).1 (γ i).2 (a j)
    have hi := (γ i).2.2
    have e : ∀ k ≤ n + 1, red (after (γ i).1 (A j) k) = after (γ i).1 (a j) k := fun k hk =>
      (congrFun (after_map red (γ i).1 (A j)) k).trans (after_congr _ _ _ (hAr j) k hk)
    rw [ht, ht, map_sub, e _ (by omega), e _ (by omega)]
  have hM : red (MM (toR (ZMod 9) (burauInt (prodW γ ++ w)))).det ≠ 0 := by
    rw [← Fw_zero_cast, map_intCast, Fw_zero_cast]
    exact det_ne_zero_of_frame ha.fix ha.span γ (by rw [hγ, det_one]; exact isUnit_one)
  have hE := det_frame hfix γ (isUnit_of_red (by rw [hH]; exact one_ne_zero)) (isUnit_of_red hM)
  have h1 := Gs_two A _ _ hE w [] rfl
  rw [burauInt_nil, toR_one, ← Fw_zero_cast] at h1
  change Gs 2 w 1 * (HH γ A).det ^ 2 = _ * TT w A at h1
  -- the sum over pairs of crossings
  set L := QQ w (A 0) (A 1) (A 2) (A 3) with hL
  have hT : TT w A = -3 * L ^ 2 := by
    have hoff : ∀ I J : Fin 6, J ≠ Fin.rev I → ∃ r, matQ w A I J = 3 * r := by
      intro I J hIJ
      refine red_zero _ ?_
      rw [matQ, hQ]
      refine vanish_common hn h0 hf ha _ _ _ _ ?_
      revert I J; decide
    let r : Fin 6 → Fin 6 → ZMod 9 := fun I J => if h : J ≠ Fin.rev I then (hoff I J h).choose else 0
    obtain ⟨t, ht⟩ : ∃ t, matQ w A 3 2 - matQ w A 0 5 = 3 * t := by
      refine red_zero _ ?_
      rw [map_sub, sub_eq_zero]
      exact (hQ 1 2 0 3).trans ((vanish_cyclic hn h0 hf ha).trans (hQ 0 1 2 3).symm)
    have hbi : matQ w A 0 5 + matQ w A 3 2 - matQ w A 1 4 = 0 := by
      have h2 := QQ_bianchi w (hAf 0) (hAf 1) (hAf 2) (hAf 3)
      rw [QQ_swap_left w (A 0) (A 2)] at h2
      refine half_nine _ _ ?_
      change 2 * (QQ w (A 0) (A 1) (A 2) (A 3) + QQ w (A 1) (A 2) (A 0) (A 3) -
        QQ w (A 0) (A 2) (A 1) (A 3)) = _
      linear_combination h2
    have h3 := pairing_nine (matQ w A) r
      (fun I J => QQ_symm w (hAf _) (hAf _) (hAf _) (hAf _)) hbi (fun I J h => by
        simp only [r]; rw [dite_eq_left h]; exact (hoff I J h).choose_spec) t
      (by linear_combination ht)
    rw [← two_mul_TT] at h3
    exact half_nine _ _ h3
  refine ⟨L, hQ 0 1 2 3, ?_⟩
  have h2 := Ideal.mem_span_singleton.1 (coeff_Fw _ w 2 (minorIdeal_le_nine w hb hf))
  have h3 : ((coeff 2 (Fw w) : ℤ) : ZMod 9) = Gs 2 w 1 := by
    rw [← Gs_cast, ← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).2 (by exact_mod_cast h2)
  obtain ⟨e, he⟩ : (3 : ℤ) ∣ coeff 2 (Fw w) := by simpa [ee, ff] using Fw_mem_Kd w (d := 4) hf 2
  rw [← h3, hT, he] at h1
  push_cast at h1
  rw [red_sq _ _ hH] at h1
  rw [he]; push_cast
  linear_combination h1

/-- **The residue of a raised braid.** -/
theorem raised_core (hn : Even n) (h0 : 0 < n) (w : BraidWord (n + 1)) (hb : Raised w.toBraid)
    (hf : 5 ≤ fx w.toBraid) {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) :
    ∃ e g : ℤ, coeff 2 (Fw w) = 3 * e ∧ (3 : ℤ) ∣ coeff 4 (Fw w) - e - g ∧ (g : ZMod 3) ≠ 0 ∧
      (e : ZMod 3) = -g * QQ w (a 0) (a 1) (a 2) (a 3) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨γ, hγ⟩ := ha.dual hn h0
  obtain ⟨H, hH⟩ := Fw_frame γ w a ha.fix.fixed hγ
  obtain ⟨L, hL, h2⟩ := coeff_two_raised hn h0 w hb hf ha γ hγ
  set G := Fw (prodW γ ++ w)
  have hdiv := Fw_mem_Kd w (d := 4) hf
  obtain ⟨f0, e0⟩ := hdiv 0
  obtain ⟨f1, e1⟩ := hdiv 1
  obtain ⟨e, e2⟩ := hdiv 2
  rw [show ee 4 0 = 4 by decide, show (3 : ℤ) ^ 4 = 81 by norm_num] at e0
  rw [show ee 4 1 = 3 by decide, show (3 : ℤ) ^ 3 = 27 by norm_num] at e1
  rw [show ee 4 2 = 1 by decide, pow_one] at e2
  have k0 : coeff 0 (Fw w) = 3 * coeff 0 H := by
    rw [hH, map_add, coeff_X_pow_mul', coeff_Phi_zero]; simp
  have k1 : coeff 1 (Fw w) = 3 * coeff 1 H - 3 * coeff 0 H := by
    rw [hH, map_add, coeff_X_pow_mul', coeff_Phi_one]; simp
  have k2 : coeff 2 (Fw w) = 3 * coeff 2 H - 3 * coeff 1 H + coeff 0 H := by
    rw [hH, map_add, coeff_X_pow_mul', show (2 : ℕ) = 0 + 2 from rfl, coeff_Phi_add_two]; simp
  have k4 : coeff 4 (Fw w) = coeff 0 G + (3 * coeff 4 H - 3 * coeff 3 H + coeff 2 H) := by
    rw [hH, map_add, coeff_X_pow_mul', show (4 : ℕ) = 2 + 2 from rfl, coeff_Phi_add_two]; simp
  refine ⟨e, coeff 0 G, e2, ?_, ?_, ?_⟩
  · refine ⟨coeff 4 H - coeff 3 H + 3 * f1 + 6 * f0, ?_⟩
    linarith
  · rw [Fw_zero_cast]
    exact det_ne_zero_of_frame ha.fix ha.span γ (by rw [hγ, det_one]; exact isUnit_one)
  · rw [e2] at h2
    push_cast at h2
    have h3 := three_red ((e : ℤ) : ZMod 9) (-((coeff 0 G : ℤ) : ZMod 9) * L ^ 2) (by linear_combination h2)
    rw [map_mul, map_neg, map_pow, hL, map_intCast, map_intCast] at h3
    exact h3

/-! ### Words for `3`-moves -/

theorem exists_move_word {h : BraidGroup (n + 1)} (hh : h ∈ moveGroup n) :
    ∃ u : BraidWord (n + 1), u.toBraid = h ∧ (∀ a : ℕ → ZMod 3, after u a = a) ∧
      ∀ a₁ a₂ a₃ a₄ : ℕ → ZMod 3, QQ u a₁ a₂ a₃ a₄ = 0 := by
  induction hh using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨g, i, rfl⟩ := hh
    obtain ⟨u, rfl⟩ := BraidWord.toBraid_surjective g
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := rfl
    have h : ∀ a : ℕ → ZMod 3, ((3 : ℕ) : ZMod 3) * ht u i a = 0 := fun a => by rw [h3, zero_mul]
    exact ⟨conjW u i 3, toBraid_conjW u i 3, fun a => after_conjW u i 3 (h a), fun a₁ a₂ a₃ a₄ => by
      rw [QQ_conjW u i 3 (h _) (h _) (h _) (h _), h3, zero_mul]⟩
  | one => exact ⟨[], BraidWord.toBraid_nil, fun _ => rfl, fun _ _ _ _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl, h1, h2⟩ := hx
    obtain ⟨v, rfl, h3, h4⟩ := hy
    refine ⟨u ++ v, toBraid_append' u v, fun a => by rw [after_append, h1, h3], fun _ _ _ _ => ?_⟩
    rw [QQ_append, h2, h4, add_zero]
  | inv x _ hx =>
    obtain ⟨u, rfl, h1, h2⟩ := hx
    have h3 : ∀ a : ℕ → ZMod 3, after (winv u) a = a := fun a => by
      have := after_winv u a; rwa [h1] at this
    refine ⟨winv u, toBraid_winv u, h3, fun a₁ a₂ a₃ a₄ => ?_⟩
    have := QQ_winv u a₁ a₂ a₃ a₄
    rwa [h1, h1, h1, h1, h2, neg_zero] at this

/-! ### The theorem for an expansion of the Jones polynomial -/

/-- `α' = c₂ / 3` modulo `3`. -/
noncomputable def alpha' (f : ℤ⟦X⟧) : ZMod 3 := ((coeff 2 f / 3 : ℤ) : ZMod 3)

/-- `α = c₄ - c₂ / 3` modulo `3`. -/
noncomputable def alpha (f : ℤ⟦X⟧) : ZMod 3 := ((coeff 4 f - coeff 2 f / 3 : ℤ) : ZMod 3)

/-- The residue `ρ = α' / α`. -/
noncomputable def rhoRes (f : ℤ⟦X⟧) : ZMod 3 := alpha' f * (alpha f)⁻¹

theorem fx_le (b : BraidGroup (n + 1)) : fx b ≤ n + 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact (Submodule.finrank_le _).trans (by simp)

theorem dvd_nine {x y : ℤ} (h : x = 3 * y) : (9 : ℤ) ∣ x ↔ ((y : ℤ) : ZMod 3) = 0 := by
  have h1 := ZMod.intCast_zmod_eq_zero_iff_dvd y 3
  rw [h1]; push_cast
  constructor <;> rintro ⟨z, hz⟩ <;> exact ⟨z, by omega⟩

/-- **The main step.** For a braid on an odd number of strands with `d = 4`, and region colours `a` of a
basis of the colourings with first colour `0`: `3 ∣ c₂`, `α ≠ 0` and `α' = -λ² α` with
`λ = Q (a₀, a₁; a₂, a₃)`. -/
theorem residue_core (hn : Even n) (w : BraidWord (n + 1)) (hf : fx w.toBraid = 5)
    {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) {f : ℤ⟦X⟧}
    (hV : IsSeries w.closure.jonesPolynomial f) :
    (3 : ℤ) ∣ coeff 2 f ∧ alpha f ≠ 0 ∧ alpha' f = -QQ w (a 0) (a 1) (a 2) (a 3) ^ 2 * alpha f := by
  have h0 : 0 < n := by have := fx_le w.toBraid; omega
  have hmem : ∀ J : Ideal ℤ⟦X⟧, OT w.toBraid ∈ J.map (algebraMap ℤ⟦X⟧ BigRing) ↔ f ∈ J := by
    obtain ⟨m, c, k, hE, hfc⟩ := hV
    intro J
    rw [OT_mem_iff w m c hE, ← hfc, Ideal.mul_unit_mem_iff_mem _ (isUnit_X_sub_one.pow k)]
  obtain ⟨h, hh, hr⟩ := exists_raise w.toBraid
  obtain ⟨u, rfl, hu, hq⟩ := exists_move_word hh
  have hW : BraidWord.toBraid (u ++ w) = u.toBraid * w.toBraid := toBraid_append' u w
  have hfW : fx (BraidWord.toBraid (u ++ w)) = 5 := by
    rw [hW, fx_mul_of_b3 (b3_moveGroup hh), hf]
  have hrW : Raised (BraidWord.toBraid (u ++ w)) := by
    rw [hW]
    exact fun x y hx hy => hr x y ((fixed_moveGroup hh _ x).1 hx) ((fixed_moveGroup hh _ y).1 hy)
  have hB : toR (ZMod 3) (burauInt (u ++ w)) = toR (ZMod 3) (burauInt w) := by
    rw [← b3_eq, ← b3_eq, hW, b3_mul, b3_moveGroup hh, one_mul]
  have haW : Bas (u ++ w) a := by
    refine ⟨⟨ha.fix.zero, ha.fix.one, fun j => ?_⟩, ha.inv, ?_⟩
    · rw [after_append, hu, ha.fix.fixed]
    · rw [hB]; exact ha.span
  have hQ : QQ (u ++ w) (a 0) (a 1) (a 2) (a 3) = QQ w (a 0) (a 1) (a 2) (a 3) := by
    rw [QQ_append, hq, zero_add, hu, hu, hu, hu]
  obtain ⟨e, g, h1, h2, h3, h4⟩ := raised_core hn h0 (u ++ w) hrW hfW.ge haW
  rw [hQ] at h4
  set l := QQ w (a 0) (a 1) (a 2) (a 3)
  -- the transfer of membership
  have htr : ∀ p q : ℤ, Fw (u ++ w) ∈ JI p q ↔ f ∈ JI p q := by
    intro p q
    rw [← OT_mem_Fw, ← hmem, hW]
    exact OT_move_J (JI p q) (fun _ h => Phi_mul_JI p q h) hh _ hf.ge
  have hKW : Fw (u ++ w) ∈ Kd 4 := (OT_mem_Fw _ _).1 (OT_mem_KB 4 _ hfW.ge)
  have hKc : f ∈ Kd 4 := (hmem _).1 (OT_mem_KB 4 _ hf.ge)
  have h5 : ((coeff 4 (Fw (u ++ w)) : ℤ) : ZMod 3) = e + g := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (by exact_mod_cast h2)
    push_cast at this; linear_combination this
  obtain ⟨e', he'⟩ : (3 : ℤ) ∣ coeff 2 f := by
    have := mem_Kd.1 hKc 2
    simpa [ee, ff] using this
  have hdiv : coeff 2 f / 3 = e' := by omega
  have memW : ∀ p q : ℤ, Fw (u ++ w) ∈ JI p q ↔ (p : ZMod 3) * e + q * (e + g) = 0 := by
    intro p q
    rw [mem_JI, dvd_nine (y := p * e + q * coeff 4 (Fw (u ++ w))) (by rw [h1]; ring)]
    push_cast; rw [h5]
    exact ⟨fun h => h.2, fun h => ⟨hKW, h⟩⟩
  have memc : ∀ p q : ℤ, f ∈ JI p q ↔ (p : ZMod 3) * e' + q * (coeff 4 f : ℤ) = 0 := by
    intro p q
    rw [mem_JI,
      dvd_nine (y := p * e' + q * coeff 4 f) (by rw [he']; ring)]
    push_cast
    exact ⟨fun h => h.2, fun h => ⟨hKc, h⟩⟩
  have key : ∀ p q : ℤ, (p : ZMod 3) * e + q * (e + g) = 0 ↔ (p : ZMod 3) * e' + q * (coeff 4 f : ℤ) = 0 :=
    fun p q => (memW p q).symm.trans ((htr p q).trans (memc p q))
  obtain ⟨s, hs⟩ := ZMod.intCast_surjective (l ^ 2)
  have h6 := (key (1 - s) s).1 (by push_cast; rw [hs, h4]; ring)
  have ha' : alpha' f = e' := by rw [alpha', hdiv]
  have haa : alpha f = (coeff 4 f : ℤ) - e' := by rw [alpha, hdiv]; push_cast; ring
  push_cast at h6
  rw [hs] at h6
  have h7 : alpha' f = -l ^ 2 * alpha f := by rw [ha', haa]; linear_combination h6
  refine ⟨⟨e', he'⟩, fun h8 => h3 ?_, h7⟩
  have h9 : (e' : ZMod 3) = 0 := by rw [← ha', h7, h8, mul_zero]
  have h10 : ((coeff 4 f : ℤ) : ZMod 3) = 0 := by rw [haa, h9, sub_zero] at h8; exact h8
  have k1 := (key 1 0).2 (by push_cast; rw [h9]; ring)
  have k2 := (key 0 1).2 (by push_cast; rw [h10]; ring)
  push_cast at k1 k2
  linear_combination k2 - k1

/-- The residue is minus the square of `λ`. -/
theorem rhoRes_eq (hn : Even n) (w : BraidWord (n + 1)) (hf : fx w.toBraid = 5)
    {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) {f : ℤ⟦X⟧}
    (hV : IsSeries w.closure.jonesPolynomial f) :
    rhoRes f = -QQ w (a 0) (a 1) (a 2) (a 3) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨-, h1, h2⟩ := residue_core hn w hf ha hV
  rw [rhoRes, h2, mul_assoc, mul_inv_cancel₀ h1, mul_one]

end JonesFitting
