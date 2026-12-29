-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Residue classes modulo 2, and the shift of a window: proofs.
-/
import OurWork.ResidueClasses.Window

/-!
# The prime `2`, and the shift of a window: proofs

Write `V = 1 + (1 - t) (1 - t ^ 3) W`.  Since `(1 - t) (1 - t ^ 3)` is `2` modulo `1 + t ^ 2`, and
`t` times it is `2` modulo `1 - t + t ^ 2`, the values of `V` determine `W` modulo `2` in both
rings: `W` is `0` or `-1` in the first and `0`, `-t`, `t (t - 1)` or `-t ^ 2` in the second.  These
are at most `2 * 4` pairs, and the pair determines the class of `V`.
-/

open scoped Manifold
open Polynomial LaurentPolynomial

namespace OurWork

/-- There is a root of `X ^ 2 - X + 1` in `ℂ` that is not real. -/
theorem exists_sixthRoot : ∃ z : ℂˣ, (z : ℂ) ^ 2 - z + 1 = 0 ∧ (z : ℂ).im ≠ 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hz : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 - ⟨1 / 2, Real.sqrt 3 / 2⟩ + 1 = 0 := by
    apply Complex.ext
    · simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
        Complex.zero_re]
      linear_combination (-1 / 4 : ℝ) * h3
    · simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
        Complex.zero_im]
      ring
  refine ⟨Units.mk0 ⟨1 / 2, Real.sqrt 3 / 2⟩ ?_, hz, ?_⟩
  · intro h
    rw [h] at hz
    norm_num at hz
  · have : Real.sqrt 3 ≠ 0 := by positivity
    simpa using this

/-- `1 + t ^ 2` divides `x` if it divides `2 x`. -/
theorem dvd_of_dvd_two_mul₄ {x : ℤ[T;T⁻¹]} (h : (1 + T 1 ^ 2) ∣ 2 * x) : (1 + T 1 ^ 2) ∣ x := by
  apply one_add_sq_dvd
  obtain ⟨g, hg⟩ := h
  have e := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 Complex.I Complex.I_ne_zero)) hg
  simp only [map_mul, map_add, map_one, map_pow, map_ofNat, eval₂_T, zpow_one, Units.val_mk0,
    Complex.I_sq, add_neg_cancel, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

/-- `1 - t + t ^ 2` divides `x` if it divides `2 x`. -/
theorem dvd_of_dvd_two_mul₆ {x : ℤ[T;T⁻¹]} (h : (1 - T 1 + T 1 ^ 2) ∣ 2 * x) :
    (1 - T 1 + T 1 ^ 2) ∣ x := by
  obtain ⟨z, hz, him⟩ := exists_sixthRoot
  apply sixthRoot_factor hz him
  obtain ⟨g, hg⟩ := h
  have e := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z) hg
  have h0 : (1 - (z : ℂ) + (z : ℂ) ^ 2) = 0 := by linear_combination hz
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, eval₂_T, zpow_one, h0,
    zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

/-- `W` is `0` or `-1` modulo `1 + t ^ 2`. -/
theorem quotient_mod₄ {W : ℤ[T;T⁻¹]} {a : ℕ}
    (h : (1 + T 1 ^ 2) ∣ 1 + (1 - T 1) * (1 - T 1 ^ 3) * W - (-1) ^ a) :
    (1 + T 1 ^ 2) ∣ W ∨ (1 + T 1 ^ 2) ∣ W + 1 := by
  obtain ⟨g, hg⟩ := h
  rcases neg_one_pow_eq_or ℤ[T;T⁻¹] a with e | e <;> rw [e] at hg
  · exact Or.inl (dvd_of_dvd_two_mul₄ ⟨g - (T 1 ^ 2 - T 1 - 1) * W, by linear_combination hg⟩)
  · exact Or.inr (dvd_of_dvd_two_mul₄ ⟨g - (T 1 ^ 2 - T 1 - 1) * W, by linear_combination hg⟩)

/-- `W` is `t e` modulo `1 - t + t ^ 2` and `2`, with `e` one of `0`, `-1`, `t - 1`, `-t`. -/
theorem quotient_mod₆ {W : ℤ[T;T⁻¹]} {b d : ℕ}
    (h : (1 - T 1 + T 1 ^ 2) ∣
      1 + (1 - T 1) * (1 - T 1 ^ 3) * W - (-1) ^ b * (2 * T 1 - 1) ^ d) :
    ∃ e m : ℤ[T;T⁻¹], (e = 0 ∨ e = -1 ∨ e = T 1 - 1 ∨ e = -T 1) ∧
      (1 - T 1 + T 1 ^ 2) ∣ W - T 1 * e - 2 * m := by
  -- `± s ^ d = 1 + 2 e + 4 m`
  have hs : ∀ k : ℕ, ∃ m : ℤ[T;T⁻¹], (2 * T 1 - 1 : ℤ[T;T⁻¹]) ^ (2 * k) = 1 + 4 * m := by
    intro k
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one ((2 * T 1 - 1 : ℤ[T;T⁻¹]) ^ 2) k
    exact ⟨(T 1 ^ 2 - T 1) * c, by rw [pow_mul]; linear_combination hc⟩
  obtain ⟨e, m, he, hem⟩ : ∃ e m : ℤ[T;T⁻¹], (e = 0 ∨ e = -1 ∨ e = T 1 - 1 ∨ e = -T 1) ∧
      (-1) ^ b * (2 * T 1 - 1) ^ d = 1 + 2 * e + 4 * m := by
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩ <;> obtain ⟨m, hm⟩ := hs k <;>
      rcases neg_one_pow_eq_or ℤ[T;T⁻¹] b with hb | hb
    · exact ⟨0, m, by simp, by rw [hm, hb]; ring⟩
    · exact ⟨-1, -m, by simp, by rw [hm, hb]; ring⟩
    · exact ⟨T 1 - 1, m * (2 * T 1 - 1), by simp, by rw [pow_succ, hm, hb]; ring⟩
    · exact ⟨-T 1, -m * (2 * T 1 - 1), by simp, by rw [pow_succ, hm, hb]; ring⟩
  obtain ⟨g, hg⟩ := h
  refine ⟨e, T 1 * m, he, dvd_of_dvd_two_mul₆ ⟨T 1 * g - (T 1 ^ 3 - T 1 - 2) * W, ?_⟩⟩
  rw [hem] at hg
  linear_combination T 1 * hg

/-- Proof of `OurWork.card_jonesClasses_two_le`. -/
theorem card_jonesClasses_two_le_proved :
    (jonesClasses 2).Finite ∧ Nat.card (jonesClasses 2) ≤ 8 := by
  have hz : (2 : ZMod 2) = 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let r := AdjoinRoot.root (Q₆ 2)
  let A : Finset (AdjoinRoot (Q₄ 2)) := {0, -1}
  let B : Finset (AdjoinRoot (Q₆ 2)) := {0, -r, r * (r - 1), -r ^ 2}
  have h20 : (2 : AdjoinRoot (Q₆ 2)) = 0 := by
    have h : AdjoinRoot.of (Q₆ 2) 2 = 0 := by rw [hz, map_zero]
    rwa [map_ofNat] at h
  have hch : ∀ x : jonesClasses 2, ∃ W : ℤ[T;T⁻¹], ev 2 (red 2 W) ∈ A ×ˢ B ∧
      (x : (ZMod 2)[T;T⁻¹] ⧸ Ideal.span {fABF 2}) =
        Ideal.Quotient.mk _ (red 2 (1 + (1 - T 1) * (1 - T 1 ^ 3) * W)) := by
    rintro ⟨x, L, w, hw, rfl⟩
    obtain ⟨w', W, a, b, d, hw', hW, ha, hb⟩ := knot_facts L
    obtain rfl := subst2_injective (hw.trans hw'.symm)
    refine ⟨W, ?_, by rw [← hW]⟩
    rw [hW] at ha hb
    rw [Finset.mem_product]
    constructor
    · change ev₄ 2 (red 2 W) ∈ A
      rcases quotient_mod₄ ha with ⟨g, hg⟩ | ⟨g, hg⟩
      · have e := congrArg (fun q => ev₄ 2 (red 2 q)) hg
        simp only [map_mul, map_add, map_one, map_pow, red_T, ev₄_T, root_Q₄, add_neg_cancel,
          zero_mul] at e
        simp [A, e]
      · have e := congrArg (fun q => ev₄ 2 (red 2 q)) hg
        simp only [map_mul, map_add, map_one, map_pow, red_T, ev₄_T, root_Q₄, add_neg_cancel,
          zero_mul] at e
        simp [A, eq_neg_of_add_eq_zero_left e]
    · change ev₆ 2 (red 2 W) ∈ B
      obtain ⟨e, m, he, g, hg⟩ := quotient_mod₆ hb
      have h0 : 1 - AdjoinRoot.root (Q₆ 2) + (AdjoinRoot.root (Q₆ 2) - 1) = 0 := by ring
      have h := congrArg (fun q => ev₆ 2 (red 2 q)) hg
      simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, red_T, ev₆_T, root_Q₆,
        h0, h20, zero_mul, sub_zero] at h
      rw [sub_eq_zero.mp h]
      rcases he with rfl | rfl | rfl | rfl
      · simp [B]
      · simp [B, r]
      · simp [B, r, red_T, ev₆_T]
      · have : AdjoinRoot.root (Q₆ 2) * -AdjoinRoot.root (Q₆ 2) = -AdjoinRoot.root (Q₆ 2) ^ 2 := by
          ring
        simp only [map_neg, red_T, ev₆_T, this]
        simp [B, r]
  choose W hWm hWx using hch
  let ψ : jonesClasses 2 → (A ×ˢ B : Finset _) := fun x => ⟨ev 2 (red 2 (W x)), hWm x⟩
  have hψ : Function.Injective ψ := by
    intro x y h
    have h' : ev 2 (red 2 (W x)) = ev 2 (red 2 (W y)) := congrArg Subtype.val h
    apply Subtype.ext
    rw [hWx x, hWx y, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hd : red 2 (1 + (1 - T 1) * (1 - T 1 ^ 3) * W x) -
        red 2 (1 + (1 - T 1) * (1 - T 1 ^ 3) * W y) =
        (1 - T 1) * (1 - T 1 ^ 3) * (red 2 (W x) - red 2 (W y)) := by
      simp only [map_add, map_mul, map_sub, map_one, map_pow, red_T]
      ring
    rw [hd]
    exact mul_dvd_mul_left _ (mul_dvd_of_ev_eq_zero (by rw [map_sub, h', sub_self]))
  have hF : Finite (jonesClasses 2) := Finite.of_injective ψ hψ
  refine ⟨Set.toFinite _, (Nat.card_le_card_of_injective ψ hψ).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product]
  exact Nat.mul_le_mul (Finset.card_le_two (a := 0) (b := -1)) Finset.card_le_four

/-- Proof of `OurWork.card_jonesWindow_two_le`. -/
theorem card_jonesWindow_two_le_proved (a : ℤ) (w : ℕ) (hw : 7 ≤ w) :
    (jonesWindow 2 a w).Finite ∧ Nat.card (jonesWindow 2 a w) ≤ 2 ^ (w - 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hfin, hc⟩ := card_jonesClasses_two_le_proved
  obtain ⟨h1, h2⟩ := card_jonesWindow_le_mul hfin a w hw
  refine ⟨h1, h2.trans ((Nat.mul_le_mul_right _ hc).trans (le_of_eq ?_))⟩
  rw [show w - 4 = 3 + (w - 7) by omega, pow_add]
  norm_num

/-! ### The shift of a window -/

/-- Multiplication by `t ^ k` maps the window at `a` into the window at `a + k`, if `t ^ k` is the
Jones polynomial of a knot modulo `p`. -/
theorem T_mul_mem_jonesWindow {p : ℕ} {J : Knot3} {k : ℤ}
    (hJ : ∀ j : ℤ, (p : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) {a : ℤ} {w : ℕ}
    {g : (ZMod p)[T;T⁻¹]} (hg : g ∈ jonesWindow p a w) : T k * g ∈ jonesWindow p (a + k) w := by
  obtain ⟨⟨L, v, hv, rfl⟩, hsupp⟩ := hg
  obtain ⟨u, U, -, -, -, hu, -⟩ := knot_facts J
  have hred : red p u = T k := by
    ext j
    rw [← red_T, coeff_red_proved, coeff_red_proved, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h := hJ (2 * j)
    rw [← hu, ← subst2_T, ← map_sub, coeff_subst2, if_pos (even_two_mul j)] at h
    have hj : 2 * j / 2 = j := by omega
    rw [hj, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h
    rw [← neg_sub]
    exact (dvd_neg.mpr h)
  obtain ⟨S, hS⟩ := Knot.exists_isConnectedSum J L
  refine ⟨⟨S, u * v, by rw [map_mul, hu, hv, jonesPolynomial_of_isConnectedSum hS], by
    rw [map_mul, hred]⟩, fun j hj => ?_⟩
  have key : (T k * red p v).coeff j = (red p v).coeff (j - k) := by
    rw [mul_comm, T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
  rw [key] at hj
  have := hsupp _ hj
  omega

/-- Proof of `OurWork.card_jonesWindow_shift`: the inverse map is the one of the mirror image. -/
theorem card_jonesWindow_shift_proved (p : ℕ) (J : Knot3) (k : ℤ)
    (hJ : ∀ j : ℤ, (p : ℤ) ∣ (J.jonesPolynomial - T (2 * k)).coeff j) (a : ℤ) (w : ℕ) :
    Nat.card (jonesWindow p (a + k) w) = Nat.card (jonesWindow p a w) := by
  have hJ' : ∀ j : ℤ, (p : ℤ) ∣ (J.mirror.jonesPolynomial - T (2 * (-k))).coeff j := by
    rw [dvd_coeff_iff] at hJ ⊢
    obtain ⟨g, hg⟩ := hJ
    refine ⟨invert g, ?_⟩
    rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_mirror, mul_neg, ← invert_T, ← map_sub, hg,
      map_mul, map_intCast]
  have hT : ∀ n : ℤ, (T (-n) * T n : (ZMod p)[T;T⁻¹]) = 1 := fun n => by
    rw [← T_add]; simp [T_zero]
  have hback : ∀ g ∈ jonesWindow p (a + k) w, T (-k) * g ∈ jonesWindow p a w := fun g hg => by
    have h := T_mul_mem_jonesWindow hJ' hg
    rwa [add_neg_cancel_right] at h
  let e : jonesWindow p a w ≃ jonesWindow p (a + k) w :=
    { toFun := fun g => ⟨T k * g.1, T_mul_mem_jonesWindow hJ g.2⟩
      invFun := fun g => ⟨T (-k) * g.1, hback g.1 g.2⟩
      left_inv := fun g => Subtype.ext (by
        change T (-k) * (T k * g.1) = g.1
        rw [← mul_assoc, hT, one_mul])
      right_inv := fun g => Subtype.ext (by
        change T k * (T (-k) * g.1) = g.1
        rw [← mul_assoc, mul_comm (T k), hT, one_mul]) }
  exact (Nat.card_congr e).symm

end OurWork
