import JonesFitting.Zeta

/-!
# The tensor `Q` modulo 3 for four independent colourings

For a basis of the four-dimensional space of colourings the entries `Q(x, y; z, w)` with a common
argument on both sides are zero modulo `3`, and `Q(k₀, k₁; k₂, k₃) = Q(k₁, k₂; k₀, k₃)` (Lemma
15.2 of the paper).
-/

open Matrix Finset TauCeti TauCeti.KnotTheory Module

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ}

/-- The region colours `a` give a basis of the colourings modulo `3` with first colour `0`. -/
structure Bas {d : ℕ} (w : BraidWord (n + 1)) (a : Fin d → ℕ → ZMod 3) : Prop where
  fix : Fix0 w a
  inv : ∃ P : Matrix (Fin d) (Fin (n + 1)) (ZMod 3), P * YY n a = 1
  span : ∀ z : Fin (n + 1) → ZMod 3, toR (ZMod 3) (burauInt w) *ᵥ z = z → z 0 = 0 →
    ∃ c, z = YY n a *ᵥ c

/-- Region colours of a fixed colouring with first colour `0`. -/
theorem fix0_reg {R : Type*} [CommRing R] (w : BraidWord (n + 1)) {ι : Type*} (y : ι → Fin (n + 1) → R)
    (h0 : ∀ j, y j 0 = 0) (hy : ∀ j, toR R (burauInt w) *ᵥ y j = y j) : Fix0 w fun j => reg (y j) where
  zero _ := rfl
  one j := by
    change (if h : 0 < n + 1 then y j ⟨0, h⟩ else 0) - 0 = 0
    rw [dite_eq_left (Nat.succ_pos n), sub_zero]; exact h0 j
  fixed j := after_of_fixed w _ (by rw [col_reg, hy])

theorem finrank_fix0 {d : ℕ} (b : BraidGroup (n + 1)) (hd : fx b = d + 1) :
    finrank (ZMod 3) (fix0 b) = d := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 := fx_le_fix0 b
  have h2 : finrank (ZMod 3) (fix0 b) < fx b := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => ?_)
    have h3 : (1 : Fin (n + 1) → ZMod 3) ∈ LinearMap.ker (b3 b - 1).mulVecLin := by
      rw [mem_fix]
      have h4 := map_mulVec_cast (R := ZMod 3) (bz b) 1
      rw [bz_one_vec] at h4
      have h5 : (fun i => (((1 : Fin (n + 1) → ℤ) i : ℤ) : ZMod 3)) = 1 := by ext i; simp
      rw [h5] at h4; exact h4
    rw [← h] at h3
    have h6 : (1 : Fin (n + 1) → ZMod 3) 0 = 0 := h3.2
    simp at h6
  omega

theorem exists_basis (w : BraidWord (n + 1)) {d : ℕ} (hd : fx w.toBraid = d + 1) :
    ∃ a : Fin d → ℕ → ZMod 3, Bas w a := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let β := Module.finBasisOfFinrankEq (ZMod 3) (fix0 w.toBraid) (finrank_fix0 _ hd)
  let y : Fin d → Fin (n + 1) → ZMod 3 := fun j => β j
  have hY : YY n (fun j => reg (y j)) = Matrix.of fun k j => y j k := by
    ext k j; exact congrFun (col_reg (y j)) k
  have hc : ∀ c : Fin d → ZMod 3, YY n (fun j => reg (y j)) *ᵥ c =
      ((∑ j, c j • β j : fix0 w.toBraid) : Fin (n + 1) → ZMod 3) := by
    intro c
    rw [hY]; ext k
    simp only [Matrix.mulVec, dotProduct, of_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun j => reg (y j), fix0_reg w y (fun j => (β j).2.2) fun j => mem_fix.1 (β j).2.1, ?_, ?_⟩
  · have hker : LinearMap.ker (YY n (fun j => reg (y j))).mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c h
      rw [Matrix.mulVecLin_apply, hc] at h
      exact funext (Fintype.linearIndependent_iff.1 β.linearIndependent c (Subtype.ext h))
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
  · intro z hz hz0
    refine ⟨β.repr ⟨z, mem_fix.2 hz, hz0⟩, ?_⟩
    rw [hc, β.sum_repr]

/-- A change of the basis. -/
theorem Bas.change {d : ℕ} {w : BraidWord (n + 1)} {a a' : Fin d → ℕ → ZMod 3} (h : Bas w a)
    (M M' : Matrix (Fin d) (Fin d) (ZMod 3)) (hM : M * M' = 1)
    (ha : ∀ j k, a' j k = ∑ i, a i k * M i j) : Bas w a' := by
  have hM' : M' * M = 1 := mul_eq_one_comm.1 hM
  have hY : YY n a' = YY n a * M := by
    ext k j
    simp only [YY, of_apply, Matrix.mul_apply, col, ha, ← Finset.sum_add_distrib, add_mul]
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_⟩, ?_, ?_⟩
  · rw [ha]; exact Finset.sum_eq_zero fun i _ => by rw [h.fix.zero, zero_mul]
  · rw [ha]; exact Finset.sum_eq_zero fun i _ => by rw [h.fix.one, zero_mul]
  · refine after_of_fixed w _ ?_
    have h1 : toR (ZMod 3) (burauInt w) * YY n a' = YY n a' := by
      rw [hY, ← Matrix.mul_assoc, B_mul_YY h.fix]
    ext k; exact congrFun (congrFun h1 k) j
  · obtain ⟨P, hP⟩ := h.inv
    exact ⟨M' * P, by rw [hY, Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul, hM']⟩
  · intro z hz hz0
    obtain ⟨c, hc⟩ := h.span z hz hz0
    exact ⟨M' *ᵥ c, by rw [hY, Matrix.mulVec_mulVec, Matrix.mul_assoc, hM, Matrix.mul_one, hc]⟩

theorem Bas.perm {d : ℕ} {w : BraidWord (n + 1)} {a : Fin d → ℕ → ZMod 3} (h : Bas w a)
    (σ : Equiv.Perm (Fin d)) : Bas w fun j => a (σ j) := by
  refine h.change (Matrix.of fun i j => if i = σ j then 1 else 0)
    (Matrix.of fun j i => if i = σ j then 1 else 0) ?_ fun j k => ?_
  · ext i i'
    simp only [Matrix.mul_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [eq_comm]
    · intro j _ hj
      rw [ite_eq_right, zero_mul]; intro h; exact hj (by rw [h]; simp)
    · simp
  · simp

/-- A dual family of conjugates of a basis. -/
theorem Bas.dual (hn : Even n) (h0 : 0 < n) {d : ℕ} {w : BraidWord (n + 1)} {a : Fin d → ℕ → ZMod 3}
    (h : Bas w a) : ∃ γ : Fin d → Conj n, HH γ a = 1 := by
  obtain ⟨P, hP⟩ := h.inv
  exact exists_dual hn h0 a (fun j => ⟨h.fix.zero j, h.fix.one j⟩) P hP

theorem fx_prodW {r : ℕ} (γ : Fin r → Conj n) (w : BraidWord (n + 1)) :
    fx w.toBraid ≤ fx (BraidWord.toBraid (prodW γ ++ w)) + r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have h1 := ih fun j => γ j.succ
    have h2 := fx_conj_sigma (BraidWord.toBraid (γ 0).1)
      (BraidWord.toBraid ((prodW fun j => γ j.succ) ++ w)) (γ 0).2
    have h3 : BraidWord.toBraid (prodW γ ++ w) = BraidWord.toBraid (γ 0).1 * BraidGroup.sigma (γ 0).2 *
        (BraidWord.toBraid (γ 0).1)⁻¹ * BraidWord.toBraid ((prodW fun j => γ j.succ) ++ w) := by
      rw [prodW, List.append_assoc, toBraid_append', toBraid_conjW, pow_one]
    rw [h3]; omega

/-- **The first vanishing**: `Q(k₀, k₁; k₀, k₁) = 0` modulo `3` for every basis. -/
theorem vanish (hn : Even n) (h0 : 0 < n) {w : BraidWord (n + 1)} (hf : 5 ≤ fx w.toBraid)
    {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) : QQ w (a 0) (a 1) (a 0) (a 1) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨γ, hγ⟩ := ha.dual hn h0
  have hht : ∀ i j, ht (γ i).1 (γ i).2 (a j) = if i = j then 1 else 0 := fun i j => by
    rw [← Matrix.one_apply, ← hγ]; rfl
  let γ₁ : Fin 2 → Conj n := ![γ 0, γ 1]
  let γ₂ : Fin 2 → Conj n := ![γ 2, γ 3]
  let a₂ : Fin 2 → ℕ → ZMod 3 := ![a 0, a 1]
  set W := prodW γ₂ ++ w with hW
  have e : prodW γ₁ ++ W = prodW γ ++ w := by
    simp only [hW, prodW, List.append_assoc, List.nil_append]; rfl
  have hz0 : ∀ j, ht (γ₂ j).1 (γ₂ j).2 (a 0) = 0 := by
    intro j; fin_cases j
    · exact (hht 2 0).trans (by simp)
    · exact (hht 3 0).trans (by simp)
  have hz1 : ∀ j, ht (γ₂ j).1 (γ₂ j).2 (a 1) = 0 := by
    intro j; fin_cases j
    · exact (hht 2 1).trans (by simp)
    · exact (hht 3 1).trans (by simp)
  have hfix : Fix0 W a₂ := by
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> fin_cases j
    · exact ha.fix.zero 0
    · exact ha.fix.zero 1
    · exact ha.fix.one 0
    · exact ha.fix.one 1
    · change after W (a 0) = a 0
      rw [hW, after_append, after_prodW _ hz0, ha.fix.fixed]
    · change after W (a 1) = a 1
      rw [hW, after_append, after_prodW _ hz1, ha.fix.fixed]
  have hH : HH γ₁ a₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · exact (hht 0 0).trans (by simp)
    · exact (hht 0 1).trans (by simp)
    · exact (hht 1 0).trans (by simp)
    · exact (hht 1 1).trans (by simp)
  have hM : (MM (toR (ZMod 3) (burauInt (prodW γ₁ ++ W)))).det ≠ 0 := by
    rw [e]; exact det_ne_zero_of_frame ha.fix ha.span γ (by rw [hγ, det_one]; exact isUnit_one)
  have hE := det_frame hfix γ₁ (by rw [hH, det_one]; exact isUnit_one) (isUnit_iff_ne_zero.2 hM)
  have h1 := Gs_one a₂ _ _ hE W [] rfl
  rw [burauInt_nil, toR_one, hH, det_one, one_pow, mul_one] at h1
  have hfx : 3 ≤ fx W.toBraid := by have := fx_prodW γ₂ w; rw [← hW] at this; omega
  have h2 := coeff_Fw _ W 1 (minorIdeal_le_three W hfx)
  have h3 : (3 : ℤ) ∣ PowerSeries.coeff 1 (Fw W) := by simpa [ee, ff] using Fw_mem_Kd W (d := 2) hfx 1
  have h4 : (3 : ℤ) ∣ Gs 1 W 1 := by
    have := dvd_sub h3 (Ideal.mem_span_singleton.1 h2)
    simpa using this
  have h5 : (Gs 1 W 1 : ZMod 3) = 0 := by
    rw [← Gs_cast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (by exact_mod_cast h4)
  rw [h5] at h1
  have h6 := (mul_eq_zero.1 h1.symm).resolve_left hM
  rw [hW, QQ_append] at h6
  have h7 := QQ_prodW γ₂ w (a₁ := a 0) (a₂ := a 1) (a₃ := a 0) (a₄ := a 1) hz0 hz1 hz0 hz1
  rw [← QQ_append, ← hW] at h6
  rw [← hW] at h7
  exact h7.symm.trans h6

theorem QQ_right_add {R : Type*} [CommRing R] (w : BraidWord (n + 1)) (x y z u v : ℕ → R) :
    QQ w x y z (fun k => u k + v k) = QQ w x y z u + QQ w x y z v := by
  have := QQ_add_right w 1 x y z u v
  simpa using this

theorem QQ_left_add {R : Type*} [CommRing R] (w : BraidWord (n + 1)) (x y z u v : ℕ → R) :
    QQ w x (fun k => u k + v k) y z = QQ w x u y z + QQ w x v y z := by
  have := QQ_add_left w 1 x u y z v
  simpa using this

theorem two_cancel {z : ZMod 3} (h : z + z = 0) : z = 0 := by revert z; decide

/-- `Q(k₀, k₁; k₀, k₂) = 0` modulo `3`. -/
theorem vanish_two (hn : Even n) (h0 : 0 < n) {w : BraidWord (n + 1)} (hf : 5 ≤ fx w.toBraid)
    {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) : QQ w (a 0) (a 1) (a 0) (a 2) = 0 := by
  have h1 := vanish hn h0 hf ha
  have h2 := vanish hn h0 hf (ha.perm (Equiv.swap 1 2))
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left] at h2
  have h3 := vanish hn h0 hf (ha.change (a' := ![a 0, fun k => a 1 k + a 2 k, a 2, a 3])
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1]
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, -1, 1, 0; 0, 0, 0, 1] (by decide) fun j k => by
      fin_cases j <;> simp [Fin.sum_univ_four])
  change QQ w (a 0) (fun k => a 1 k + a 2 k) (a 0) (fun k => a 1 k + a 2 k) = 0 at h3
  rw [QQ_right_add, QQ_left_add, QQ_left_add, h1, h2,
    QQ_symm w (ha.fix.fixed 0) (ha.fix.fixed 2) (ha.fix.fixed 0) (ha.fix.fixed 1)] at h3
  exact two_cancel (by linear_combination h3)

/-- `Q` is zero modulo `3` if the two pairs have a common colouring. -/
theorem vanish_common (hn : Even n) (h0 : 0 < n) {w : BraidWord (n + 1)} (hf : 5 ≤ fx w.toBraid)
    {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) (i j k l : Fin 4)
    (h : i = k ∨ i = l ∨ j = k ∨ j = l) : QQ w (a i) (a j) (a k) (a l) = 0 := by
  have key : ∀ i j l, QQ w (a i) (a j) (a i) (a l) = 0 := by
    intro i j l
    by_cases hij : i = j
    · subst hij
      have := QQ_swap_left w (a i) (a i) (a i) (a l)
      exact two_cancel (by linear_combination this)
    by_cases hil : i = l
    · subst hil
      have := QQ_swap_right w (a i) (a j) (a i) (a i)
      exact two_cancel (by linear_combination this)
    by_cases hjl : j = l
    · subst hjl
      obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
        revert i j; decide
      have := vanish hn h0 hf (ha.perm σ)
      rwa [h1, h2] at this
    · obtain ⟨σ, h1, h2, h3⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j ∧ σ 2 = l := by
        revert i j l; decide
      have := vanish_two hn h0 hf (ha.perm σ)
      rwa [h1, h2, h3] at this
  rcases h with rfl | rfl | rfl | rfl
  · exact key _ _ _
  · rw [QQ_swap_right, key, neg_zero]
  · rw [QQ_swap_left, key, neg_zero]
  · rw [QQ_swap_left, QQ_swap_right, key]; simp

/-- `Q(k₁, k₂; k₀, k₃) = Q(k₀, k₁; k₂, k₃)` modulo `3`. -/
theorem vanish_cyclic (hn : Even n) (h0 : 0 < n) {w : BraidWord (n + 1)} (hf : 5 ≤ fx w.toBraid)
    {a : Fin 4 → ℕ → ZMod 3} (ha : Bas w a) :
    QQ w (a 1) (a 2) (a 0) (a 3) = QQ w (a 0) (a 1) (a 2) (a 3) := by
  have h3 := vanish hn h0 hf (ha.change
    (a' := ![fun k => a 0 k + a 2 k, fun k => a 1 k + a 3 k, a 2, a 3])
    !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1]
    !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1] (by decide) fun j k => by
      fin_cases j <;> simp [Fin.sum_univ_four])
  change QQ w (fun k => a 0 k + a 2 k) (fun k => a 1 k + a 3 k) (fun k => a 0 k + a 2 k)
    (fun k => a 1 k + a 3 k) = 0 at h3
  have v := vanish_common hn h0 hf ha
  have f := ha.fix.fixed
  rw [QQ_right_add, QQ_left_add, QQ_left_add] at h3
  have s : ∀ x y z : ℕ → ZMod 3, QQ w (fun k => a 0 k + a 2 k) x y z =
      QQ w (a 0) x y z + QQ w (a 2) x y z := by
    intro x y z
    rw [QQ_swap_left, QQ_left_add, QQ_swap_left w x (a 0), QQ_swap_left w x (a 2)]; ring
  have s' : ∀ x y z : ℕ → ZMod 3, QQ w x y (fun k => a 0 k + a 2 k) z =
      QQ w x y (a 0) z + QQ w x y (a 2) z := by
    intro x y z
    rw [QQ_swap_right, QQ_right_add, QQ_swap_right w x y z (a 0), QQ_swap_right w x y z (a 2)]; ring
  simp only [s, s'] at h3
  rw [v 0 1 0 1 (by decide), v 0 1 2 1 (by decide), v 2 1 0 1 (by decide), v 2 1 2 1 (by decide),
    v 0 3 0 1 (by decide), v 2 3 2 1 (by decide), v 0 1 0 3 (by decide), v 2 1 2 3 (by decide),
    v 0 3 0 3 (by decide), v 0 3 2 3 (by decide), v 2 3 0 3 (by decide), v 2 3 2 3 (by decide),
    QQ_symm w (f 0) (f 3) (f 2) (f 1), QQ_symm w (f 2) (f 3) (f 0) (f 1),
    QQ_swap_left w (a 1) (a 2)] at h3
  exact (sub_eq_zero.1 (two_cancel (by linear_combination h3))).symm

end JonesFitting
