import JonesFitting.Bridge

/-!
# The value at the sixth root of unity

Let `γ` be a conjugate of a letter whose vector pairs with a colouring that the braid `b` fixes to a
number different from zero. Then the value of the state sum of `b` at `t = e^{iπ/3}` is `1 + t` times the
value for `γ b`. This replaces Lemma 16.2 of the paper.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ} {a : ℂˣ} (ha : Special a)

theorem uw_append (w w' : BraidWord (n + 1)) : uw a (w ++ w') = uw a w * uw a w' := by
  induction w with
  | nil => simp [uw]
  | cons l w ih => rw [List.cons_append, uw, uw, ih, mul_assoc]

theorem uw_winv (w : BraidWord (n + 1)) : uw a (winv w) * uw a w = 1 := by
  induction w with
  | nil => simp [uw, winv]
  | cons l w ih =>
    rw [winv, uw_append, uw, uw, uw, mul_one, mul_assoc, ← mul_assoc _ (a ^ (l.2 : ℤ)), ← _root_.zpow_add]
    simp [ih]

theorem uw_conjW (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) : uw a (conjW g i 1) = a := by
  rw [conjW, uw_append, uw_append, List.replicate_one, uw, uw]
  have := uw_winv (a := a) g
  calc uw a g * (a ^ (((1 : ℤˣ)) : ℤ) * 1 * uw a (winv g)) = a * (uw a (winv g) * uw a g) := by
        simp; rw [mul_left_comm, mul_comm (uw a g)]
    _ = a := by rw [this, mul_one]

include ha in
/-- The state sum at the root of unity is a multiple of the trace of the matrix `W`. -/
theorem trace_W_eq : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ w : BraidWord (n + 1),
    trace (W ha w.toBraid) = κ * ((uw a w : ℂˣ) : ℂ) * FF (a⁻¹ ^ 4) w 1 := by
  have hd : jonesDelta a ≠ 0 := by
    intro h; have := delta_sq ha; rw [h] at this; norm_num at this
  have hq : -((a ^ 2 : ℂˣ) : ℂ) ≠ 0 := neg_ne_zero.2 (Units.ne_zero _)
  refine ⟨3 ^ (n + 1) * (jonesDelta a) * (-((a ^ 2 : ℂˣ) : ℂ)) ^ (n + 1) /
    (jonesDelta a ^ (n + 1) * -((a ^ 2 : ℂˣ) : ℂ)), ?_, fun w => ?_⟩
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd) (pow_ne_zero _ hq))
      (mul_ne_zero (pow_ne_zero _ hd) hq)
  · have h1 := markov_eq_trace ha n le_rfl
      (jones (n + 1) a w.toBraid : TemperleyLieb ℂ (jonesDelta a) (n + 1))
    have h2 := neg_q_mul_markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) n
      (jones (n + 1) a w.toBraid : TemperleyLieb ℂ (jonesDelta a) (n + 1))
    rw [openTrace_eq] at h2
    change _ = jonesDelta a ^ (n + 1) * trace (W ha w.toBraid) at h1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hd) hq)]
    linear_combination ((a ^ 2 : ℂˣ) : ℂ) * h1 + 3 ^ (n + 1) * h2

theorem b3_eq (w : BraidWord (n + 1)) : b3 w.toBraid = toR (ZMod 3) (burauInt w) := rfl

include ha in
theorem trace_U_mul_W (b : BraidGroup (n + 1)) (k u : Fin (n + 1) → ZMod 3) (hk : b3 b *ᵥ k = k)
    (hu : om u k ≠ 0) : trace (U ha u * W ha b) = 0 := by
  have h1 : W ha b * U ha k = U ha k * W ha b := by rw [W_mul_U, hk]
  have h2 : trace (U ha u * W ha b) = chi ha (-om u k) * trace (U ha u * W ha b) := by
    calc trace (U ha u * W ha b) = trace (U ha (-k) * (U ha k * (U ha u * W ha b))) := by
          rw [← mul_assoc, U_neg_mul, one_mul]
      _ = trace (U ha k * (U ha u * W ha b) * U ha (-k)) := trace_mul_comm _ _
      _ = chi ha (-om u k) * trace (U ha u * (U ha k * W ha b) * U ha (-k)) := by
          rw [← mul_assoc, U_comm ha u k, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul,
            mul_assoc (U ha u)]
      _ = _ := by
          rw [← h1, ← mul_assoc, mul_assoc _ (U ha k), U_mul_neg, mul_one]
  have h3 : chi ha (-om u k) ≠ 1 := by
    have h4 := om3_root ha
    have hne := chi_ne_one ha
    have hc : -om u k = 1 ∨ -om u k = 2 := by
      revert hu; generalize om u k = m; revert m; decide
    have h5 : om3 a ≠ 1 := by
      intro h; rw [h] at h4; norm_num at h4
    rcases hc with h | h <;> rw [h]
    · rwa [chi_one]
    · rw [chi_two]; intro h6; rw [h6] at h4
      have h7 : om3 a = -2 := by linear_combination h4
      rw [h7] at h6; norm_num at h6
  have h4 : (1 - chi ha (-om u k)) * trace (U ha u * W ha b) = 0 := by linear_combination h2
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h3.symm)

include ha in
/-- **One step.** The state sum of `w` at the root of unity is `1 + t` times that of `γ w`. -/
theorem zeta_step (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (w : BraidWord (n + 1))
    (k : ℕ → ZMod 3) (hk : after w k = k) (hg : ht g i k ≠ 0) :
    FF (a⁻¹ ^ 4) w (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      (1 + ((a⁻¹ : ℂˣ) : ℂ) ^ 4) * FF (a⁻¹ ^ 4) (conjW g i 1 ++ w) 1 := by
  obtain ⟨κ, hκ, h⟩ := trace_W_eq (n := n) ha
  have hi : (i : ℕ) + 1 < n + 1 := by have := i.2; omega
  set G := BraidWord.toBraid g
  set b := BraidWord.toBraid w
  set u := uv (ZMod 3) (n + 1) i
  let k' : Fin (n + 1) → ZMod 3 := col (after g k)
  have hk' : b3 (G⁻¹ * b * G) *ᵥ k' = k' := by
    have h1 : b3 G *ᵥ k' = col k := col_burau g k
    have h2 : b3 b *ᵥ (col k : Fin (n + 1) → ZMod 3) = col k := by
      have := col_burau w k; rwa [hk] at this
    have h3 : b3 G⁻¹ *ᵥ (col k : Fin (n + 1) → ZMod 3) = k' := binv_col g k
    rw [b3_mul, b3_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2, h3]
  have hom : om u k' = ht g i k := by
    rw [om_uv hi]; simp only [k', col, ht]; ring
  have t1 : trace (U ha u * W ha (G⁻¹ * b * G)) = 0 :=
    trace_U_mul_W ha _ k' u hk' (by rw [hom]; exact hg)
  have t2 : trace (U ha (-u) * W ha (G⁻¹ * b * G)) = 0 :=
    trace_U_mul_W ha _ k' (-u) hk' (by rw [om_neg_left, hom]; exact neg_ne_zero.2 hg)
  have t0 : trace (W ha (G⁻¹ * b * G)) = trace (W ha b) := by
    rw [W_mul, trace_mul_comm, ← W_mul]; congr 2; group
  have h1 : trace (W ha (BraidWord.toBraid (conjW g i 1 ++ w))) =
      ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) * (jonesDelta a / 3)) * trace (W ha b) := by
    have e : trace (W ha (BraidWord.toBraid (conjW g i 1 ++ w))) =
        trace (W ha (BraidGroup.sigma i) * W ha (G⁻¹ * b * G)) := by
      rw [toBraid_append', toBraid_conjW, pow_one, ← W_mul,
        show BraidGroup.sigma i * (G⁻¹ * b * G) = (BraidGroup.sigma i * G⁻¹ * b) * G by group,
        W_mul ha _ G, trace_mul_comm, ← W_mul]
      congr 2
      change G * BraidGroup.sigma i * G⁻¹ * b = G * (BraidGroup.sigma i * G⁻¹ * b)
      group
    rw [e, W_sigma, S, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, add_mul, add_mul, one_mul,
      trace_add, trace_smul, trace_smul, trace_add, trace_add, t0, t1, t2]
    simp only [smul_eq_mul]; ring
  rw [h, h, uw_append, uw_conjW, Units.val_mul] at h1
  have hu : ((uw a w : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hs := ha.root
  have hab := a.mul_inv
  have ha0 : (a : ℂ) ≠ 0 := Units.ne_zero _
  rw [jonesDelta_def] at h1
  set A := (a : ℂ)
  set B := ((a⁻¹ : ℂˣ) : ℂ)
  set F := FF (a⁻¹ ^ 4) w (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  set F' := FF (a⁻¹ ^ 4) (conjW g i 1 ++ w) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have h2 : A * F' = (A + B * ((-A ^ 2 - B ^ 2) / 3)) * F := by
    have : κ * (uw a w : ℂ) * (A * F') = κ * (uw a w : ℂ) * ((A + B * ((-A ^ 2 - B ^ 2) / 3)) * F) := by
      linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero hκ hu) this
  apply mul_left_cancel₀ ha0
  have h3 : (1 + B ^ 4) * (A + B * ((-A ^ 2 - B ^ 2) / 3)) = A := by
    linear_combination (-A / 3) * hs + ((1 + B ^ 4) * (B ^ 3 - A) / 3) * hab
  linear_combination (-(1 + B ^ 4)) * h2 - F * h3

/-- The steps for several conjugates. -/
theorem zeta_prod {r : ℕ} (γ : Fin r → Conj n) (w : BraidWord (n + 1)) (k : Fin r → ℕ → ZMod 3)
    (hk : ∀ j, after w (k j) = k j) (hγ : HH γ k = 1) (ha : Special a) :
    FF (a⁻¹ ^ 4) w (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      (1 + ((a⁻¹ : ℂˣ) : ℂ) ^ 4) ^ r * FF (a⁻¹ ^ 4) (prodW γ ++ w) 1 := by
  induction r with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ r ih =>
    have h1 : ∀ i j, ht (γ i).1 (γ i).2 (k j) = if i = j then 1 else 0 := fun i j => by
      rw [← Matrix.one_apply, ← hγ]; rfl
    rw [ih (fun j => γ j.succ) (fun j => k j.succ) (fun j => hk _) (by
        ext i j; rw [HH, of_apply, h1, Matrix.one_apply]; simp [Fin.succ_inj]),
      zeta_step ha (γ 0).1 (γ 0).2 ((prodW fun j => γ j.succ) ++ w) (k 0) (by
        rw [after_append, after_prodW _ fun j => by rw [h1, ite_eq_right (Fin.succ_ne_zero j)], hk]) (by
        rw [h1, ite_eq_left rfl]; decide), pow_succ, prodW, List.append_assoc]
    ring

end JonesFitting
