import JonesFitting.Vanish

/-!
# Colourings modulo 9 of a raised braid

If a braid is raised, then every colouring modulo `3` with first colour `0` lifts to a colouring modulo
`9` with first colour `0`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory Module

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ}

theorem kap_eq_zero_vec {R : Type*} [CommRing R] (φ : (Fin (n + 1) → R) →ₗ[R] R)
    (h0 : φ (Pi.single 0 1) = 0) (h : ∀ i, i + 1 < n + 1 → φ (uv R (n + 1) i) = 0) : φ = 0 := by
  have h1 : ∀ k (hk : k < n + 1), φ (Pi.single ⟨k, hk⟩ 1) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have := h k hk
      rwa [uv_eq hk, map_add, ih, zero_add] at this
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
  simpa using h1 k k.2

theorem kap_oneR_uv {R : Type*} [CommRing R] {i : ℕ} (h : i + 1 < n + 1) :
    kap (oneR R) (uv R (n + 1) i) = 0 := by rw [kap_uv _ h, oneR_two, sub_self]

/-- The covector of region colours in terms of the form `om`. -/
theorem kap_eq_om {R : Type*} [CommRing R] (a : ℕ → R) (h0 : a 0 = 0) : ∃ c : R,
    ∀ z : Fin (n + 1) → R, kap a z = om (col a) z + c * kap (oneR R) z := by
  let c := ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * (col a : Fin (n + 1) → R) j
  refine ⟨c, fun z => ?_⟩
  let φ : (Fin (n + 1) → R) →ₗ[R] R :=
    { toFun := fun z => kap a z - (om (col a) z + c * kap (oneR R) z)
      map_add' := fun x y => by simp only [kap_add, om_add_right]; ring
      map_smul' := fun r x => by simp only [kap_smul, om_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ : φ = 0 := by
    refine kap_eq_zero_vec φ ?_ fun i hi => ?_
    · change kap a _ - (om (col a) _ + c * kap (oneR R) _) = 0
      rw [kap_single, kap_single, om_skew, om_zero_vec]
      simp [c, col, h0, oneR]
    · change kap a _ - (om (col a) _ + c * kap (oneR R) _) = 0
      rw [kap_uv a hi, kap_oneR_uv hi, om_skew, om_uv hi]
      simp only [col]; ring
  exact sub_eq_zero.1 (LinearMap.congr_fun hφ z)

/-- Region colours whose covector does not change are fixed. -/
theorem after_of_kap {R : Type*} [CommRing R] (w : BraidWord (n + 1)) (a : ℕ → R)
    (h : ∀ z : Fin (n + 1) → R, kap a (toR R (burauInt w) *ᵥ z) = kap a z) : after w a = a := by
  funext k
  induction k with
  | zero => exact after_zero w a
  | succ k ih =>
    by_cases hk : k < n + 1
    · have h1 := h (Pi.single ⟨k, hk⟩ 1)
      rw [kap_burau, kap_single, kap_single] at h1
      simp only at h1
      rw [ih] at h1
      exact sub_left_injective h1
    · exact after_large w a _ (by omega)

theorem kap_partial {R : Type*} [CommRing R] (t : ℕ → R) (z : Fin (n + 1) → R) :
    kap (fun k => ∑ m ∈ Finset.range k, t m) z = ∑ k : Fin (n + 1), t k * z k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_range_succ]; ring

/-- The reduction from `ℤ/9` to `ℤ/3`. -/
def red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by norm_num) (ZMod 3)

/-- **The lift to `ℤ/9`.** -/
theorem exists_lift_nine (w : BraidWord (n + 1)) (hb : Raised w.toBraid) (a : ℕ → ZMod 3)
    (h0 : a 0 = 0) (h1 : a 1 = 0) (ha : after w a = a) :
    ∃ A : ℕ → ZMod 9, A 0 = 0 ∧ A 1 = 0 ∧ after w A = A ∧ ∀ k ≤ n + 1, red (A k) = a k := by
  obtain ⟨x, hx⟩ := exists_lift (col a : Fin (n + 1) → ZMod 3)
  have hF : Fixed w.toBraid x := by
    rw [fixed_iff, hx]
    have := col_burau w a
    rwa [ha] at this
  obtain ⟨t, ht⟩ := exists_correction hb hF
  let X : Fin (n + 1) → ZMod 9 := fun i => (x i : ZMod 9)
  let T : ℕ → ZMod 9 := fun k => if h : k < n + 1 then (t ⟨k, h⟩ : ZMod 9) else 0
  let τ : ℕ → ZMod 9 := fun k => ∑ m ∈ Finset.range k, T m
  let ā := reg X
  let c := ā 1 - 3 * τ 1
  let A : ℕ → ZMod 9 := fun k => ā k - c * oneR (ZMod 9) k - 3 * τ k
  have hr3 : red 3 = 0 := by decide
  have hāa : ∀ k ≤ n + 1, red (ā k) = a k := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; exact map_zero _
    | succ k ih =>
      intro hk
      have hk' : k < n + 1 := by omega
      change red ((if h : k < n + 1 then X ⟨k, h⟩ else 0) - ā k) = _
      rw [dite_eq_left hk', map_sub, ih (by omega)]
      have h2 := congrFun hx ⟨k, hk'⟩
      have h3 : red (X ⟨k, hk'⟩) = ((x ⟨k, hk'⟩ : ℤ) : ZMod 3) := map_intCast red _
      rw [h3, h2, col]; ring
  have hc : red c = 0 := by
    change red (ā 1 - 3 * τ 1) = 0
    rw [map_sub, map_mul, hr3, zero_mul, sub_zero, hāa 1 (by omega), h1]
  refine ⟨A, ?_, ?_, ?_, fun k hk => ?_⟩
  · simp [A, ā, τ, reg, oneR]
  · simp only [A, c]
    have : oneR (ZMod 9) 1 = 1 := rfl
    rw [this]; ring
  · refine after_of_kap w A fun z => ?_
    obtain ⟨c', hc'⟩ := kap_eq_om (n := n) ā rfl
    have hA : ∀ z : Fin (n + 1) → ZMod 9, kap A z =
        om X z + (c' - c) * kap (oneR (ZMod 9)) z - 3 * ∑ k : Fin (n + 1), (t k : ZMod 9) * z k := by
      intro z
      have e1 : kap A z = kap ā z - c * kap (oneR (ZMod 9)) z - 3 * kap τ z := by
        simp only [kap, Finset.mul_sum, ← Finset.sum_sub_distrib, A]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, hc', kap_partial, col_reg]
      have e2 : ∑ k : Fin (n + 1), T k * z k = ∑ k : Fin (n + 1), (t k : ZMod 9) * z k :=
        Finset.sum_congr rfl fun k _ => by
          have hk : (k : ℕ) < n + 1 := k.2
          simp only [T, hk, dite_true]
      rw [e2]; ring
    obtain ⟨y, rfl⟩ : ∃ y : Fin (n + 1) → ℤ, (fun i => (y i : ZMod 9)) = z := by
      choose y hy using fun i => ZMod.intCast_surjective (z i)
      exact ⟨y, funext hy⟩
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).2 (by exact_mod_cast ht y)
    have h3 : toR (ZMod 9) (burauInt w) *ᵥ (fun i => (y i : ZMod 9)) =
        fun i => ((bz w.toBraid *ᵥ y) i : ZMod 9) := map_mulVec_cast _ _
    have h4 := kap_burau_oneR (R := ZMod 9) w fun i => (y i : ZMod 9)
    rw [hA, hA, h4, h3, ← om_cast, ← om_cast]
    have h5 : om x (y - bz w.toBraid *ᵥ y) = om x y - om x (bz w.toBraid *ᵥ y) := by
      rw [sub_eq_add_neg, om_add_right, om_neg_right]; ring
    have h6 : t ⬝ᵥ (y - bz w.toBraid *ᵥ y) = (∑ k, t k * y k) - ∑ k, t k * (bz w.toBraid *ᵥ y) k := by
      rw [dotProduct_sub]; rfl
    rw [h5, h6] at h2
    push_cast at h2 ⊢
    linear_combination -h2
  · simp only [A, map_sub, map_mul, hc, hr3, zero_mul, sub_zero]
    exact hāa k hk

/-! ### Change of the ring -/

theorem QQ_congr {R : Type*} [CommRing R] (w : BraidWord (n + 1)) :
    ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ → R, (∀ k ≤ n + 1, a₁ k = b₁ k) → (∀ k ≤ n + 1, a₂ k = b₂ k) →
      (∀ k ≤ n + 1, a₃ k = b₃ k) → (∀ k ≤ n + 1, a₄ k = b₄ k) →
      QQ w a₁ a₂ a₃ a₄ = QQ w b₁ b₂ b₃ b₄ := by
  induction w with
  | nil => intros; rfl
  | cons l w ih =>
    intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ h₁ h₂ h₃ h₄
    have hl := l.1.2
    have ht : ∀ a b : ℕ → R, (∀ k ≤ n + 1, a k = b k) →
        ∀ k ≤ n + 1, turn l.1 (sgn R l) a k = turn l.1 (sgn R l) b k := by
      intro a b h k hk
      simp only [turn]
      rw [h _ (by omega), h _ (by omega), h _ (by omega), h k hk]
    rw [QQ, QQ, ih _ _ _ _ _ _ _ _ (ht _ _ h₁) (ht _ _ h₂) (ht _ _ h₃) (ht _ _ h₄)]
    simp only [cross]
    rw [h₁ _ (by omega), h₁ _ (by omega), h₁ _ (by omega), h₂ _ (by omega), h₂ _ (by omega),
      h₂ _ (by omega), h₃ _ (by omega), h₃ _ (by omega), h₃ _ (by omega), h₄ _ (by omega),
      h₄ _ (by omega), h₄ _ (by omega)]

theorem turn_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : Fin (n + 1 - 1) × ℤˣ) (a : ℕ → R) :
    (fun k => φ (turn l.1 (sgn R l) a k)) = turn l.1 (sgn S l) fun k => φ (a k) := by
  funext k
  simp only [turn]
  split_ifs <;> simp [sgn]

theorem QQ_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : BraidWord (n + 1)) :
    ∀ a₁ a₂ a₃ a₄ : ℕ → R, φ (QQ w a₁ a₂ a₃ a₄) =
      QQ w (fun k => φ (a₁ k)) (fun k => φ (a₂ k)) (fun k => φ (a₃ k)) fun k => φ (a₄ k) := by
  induction w with
  | nil => intros; exact map_zero _
  | cons l w ih =>
    intro a₁ a₂ a₃ a₄
    rw [QQ, QQ, map_add, ih]
    simp only [turn_map]
    simp [cross, sgn]

theorem after_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : BraidWord (n + 1)) :
    ∀ a : ℕ → R, (fun k => φ (after w a k)) = after w fun k => φ (a k) := by
  induction w with
  | nil => intro a; rfl
  | cons l w ih => intro a; rw [after, after, ih, turn_map]

theorem after_congr {R : Type*} [CommRing R] (w : BraidWord (n + 1)) :
    ∀ a b : ℕ → R, (∀ k ≤ n + 1, a k = b k) → ∀ k ≤ n + 1, after w a k = after w b k := by
  induction w with
  | nil => intro a b h; exact h
  | cons l w ih =>
    intro a b h
    refine ih _ _ fun k hk => ?_
    have hl := l.1.2
    simp only [turn]
    rw [h _ (by omega), h _ (by omega), h _ (by omega), h k hk]

end JonesFitting
