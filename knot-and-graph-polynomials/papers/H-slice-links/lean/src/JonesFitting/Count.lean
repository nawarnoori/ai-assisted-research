import Mathlib

/-!
# Counting the power of `x`

`B` is an algebra with odd elements `θ a` that anticommute, in two groups: `θ (inl q)` for `q < p`
and `θ (inr i)` for `i < r`. `τ` is a linear functional that satisfies a rule of integration by
parts: `x * τ (∂ h)` is a combination of values of `τ` at multiples of the `θ (inl q)` and of
`x` times other values. If `τ` is divisible by `x ^ N` on the products of all `θ`, then `τ 1` times
`x ^ ⌈p / 2⌉` is divisible by `x ^ N`. This is the count of the paper, without the exponential.
-/

open Finset

namespace JonesFitting

section products

variable {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B] (θ : ι → B)

/-- The product of the elements `θ a` for `a` in a list. -/
def lp (L : List ι) : B := (L.map θ).prod

@[simp] theorem lp_nil : lp θ [] = 1 := rfl

@[simp] theorem lp_cons (a : ι) (L : List ι) : lp θ (a :: L) = θ a * lp θ L := by simp [lp]

variable {θ}

theorem mul_lp_eq_zero (hc : ∀ a b, θ a * θ b = -(θ b * θ a)) {a : ι} (ha : θ a * θ a = 0)
    {L : List ι} (hL : a ∈ L) : θ a * lp θ L = 0 := by
  induction L with
  | nil => simp at hL
  | cons b L ih =>
    rw [lp_cons, ← mul_assoc]
    rcases List.mem_cons.1 hL with rfl | h
    · rw [ha, zero_mul]
    · rw [hc, neg_mul, mul_assoc, ih h, mul_zero, neg_zero]

theorem der_lp {D : B →ₗ[R] B} {a : ι} (hD : ∀ b, b ≠ a → ∀ h, D (θ b * h) = -(θ b * D h))
    {L : List ι} (hL : a ∉ L) (h : B) : D (lp θ L * h) = (-1 : R) ^ L.length • (lp θ L * D h) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.mem_cons, not_or] at hL
    rw [lp_cons, mul_assoc, hD b (Ne.symm hL.1), ih hL.2, List.length_cons, pow_succ,
      mul_neg_one, neg_smul, mul_smul_comm, mul_assoc]

theorem hat_lp {hat : B →ₐ[R] B} (hh : ∀ a, hat (θ a) = -θ a) (L : List ι) :
    hat (lp θ L) = (-1 : R) ^ L.length • lp θ L := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [lp_cons, map_mul, hh, ih, List.length_cons, pow_succ, mul_neg_one, neg_smul,
      mul_smul_comm, neg_mul, smul_neg]

end products

variable {R B : Type*} [CommRing R] [IsDomain R] [Ring B] [Algebra R B] {p r : ℕ}

/-- The data of the count. -/
structure CountData (x : R) (N : ℕ) (τ : B →ₗ[R] R) (hat : B →ₐ[R] B) (θ : Fin p ⊕ Fin r → B)
    (D : Fin p ⊕ Fin r → B →ₗ[R] B) : Prop where
  comm : ∀ a b, θ a * θ b = -(θ b * θ a)
  sq : ∀ q, θ (Sum.inl q) * θ (Sum.inl q) = 0
  hat_neg : ∀ a, hat (θ a) = -θ a
  der_self : ∀ a h, D a (θ a * h) = h - θ a * D a h
  der_ne : ∀ a b, b ≠ a → ∀ h, D a (θ b * h) = -(θ b * D a h)
  parts : ∀ a h, ∃ (b : Fin p → B) (b' : B),
    x * τ (D a h) = ∑ q, τ (θ (Sum.inl q) * h * b q) + x * τ (hat h * b')
  top : ∀ L : List (Fin p ⊕ Fin r), L.Nodup → (∀ a, a ∈ L) → ∀ f, x ^ N ∣ τ (lp θ L * f)

variable {x : R} {N : ℕ} {τ : B →ₗ[R] R} {hat : B →ₐ[R] B} {θ : Fin p ⊕ Fin r → B}
  {D : Fin p ⊕ Fin r → B →ₗ[R] B}

/-- One integration by parts. -/
theorem CountData.step (H : CountData x N τ hat θ D) {a : Fin p ⊕ Fin r} {L : List (Fin p ⊕ Fin r)}
    (ha : a ∉ L) (f : B) : ∃ (b : Fin p → B) (g : B),
      x * τ (lp θ L * f) = ∑ q, τ (θ (Sum.inl q) * lp θ (a :: L) * b q) +
        x * τ (lp θ (a :: L) * g) := by
  obtain ⟨b, b', hb⟩ := H.parts a (lp θ (a :: L) * f)
  have h1 : D a (lp θ (a :: L) * f) =
      lp θ L * f - (-1 : R) ^ L.length • (lp θ (a :: L) * D a f) := by
    rw [lp_cons, mul_assoc, H.der_self, der_lp (H.der_ne a) ha, mul_smul_comm, mul_assoc]
  refine ⟨fun q => f * b q, (-1 : R) ^ L.length • D a f +
    (-1 : R) ^ (a :: L).length • (hat f * b'), ?_⟩
  rw [h1, map_sub, map_smul, map_mul hat, hat_lp H.hat_neg, smul_mul_assoc, smul_mul_assoc,
    map_smul] at hb
  rw [mul_add, map_add, mul_smul_comm, mul_smul_comm, map_smul, map_smul, ← mul_assoc _ (hat f)]
  simp only [← mul_assoc] at hb ⊢
  linear_combination hb

/-- If all `θ (inl q)` are present, `τ` is divisible by `x ^ N`. -/
theorem CountData.dvd_of_full (H : CountData x N τ hat θ D) (hx : x ≠ 0) :
    ∀ (k : ℕ) (L : List (Fin p ⊕ Fin r)), p + r - L.length ≤ k → L.Nodup →
      (∀ q, Sum.inl q ∈ L) → ∀ f, x ^ N ∣ τ (lp θ L * f) := by
  intro k
  induction k with
  | zero =>
    intro L hk hL hq f
    refine H.top L hL (fun a => ?_) f
    have h1 : L.toFinset = univ := by
      refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
      rw [List.toFinset_card_of_nodup hL]; simp; omega
    have := Finset.mem_univ a
    rwa [← h1, List.mem_toFinset] at this
  | succ k ih =>
    intro L hk hL hq f
    by_cases hall : ∀ a, a ∈ L
    · exact H.top L hL hall f
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    obtain ⟨b, g, hb⟩ := H.step ha f
    have h0 : ∀ q, θ (Sum.inl q) * lp θ (a :: L) = 0 := fun q =>
      mul_lp_eq_zero H.comm (H.sq q) (List.mem_cons_of_mem _ (hq q))
    simp only [h0, zero_mul, map_zero, Finset.sum_const_zero, zero_add] at hb
    rw [mul_left_cancel₀ hx hb]
    exact ih (a :: L) (by simp; omega) (List.nodup_cons.2 ⟨ha, hL⟩)
      (fun q => List.mem_cons_of_mem _ (hq q)) g

/-- The count for a product of some of the `θ (inl q)`. -/
theorem CountData.dvd_partial (H : CountData x N τ hat θ D) (hx : x ≠ 0) :
    ∀ (k : ℕ) (L : List (Fin p)), p - L.length ≤ k → L.Nodup → ∀ f,
      x ^ N ∣ x ^ ((p - L.length + 1) / 2) * τ (lp θ (L.map Sum.inl) * f) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro L hk hL f
    by_cases hall : ∀ q, q ∈ L
    · refine Dvd.dvd.mul_left (H.dvd_of_full hx _ _ le_rfl (hL.map Sum.inl_injective) ?_ f) _
      intro q; exact List.mem_map_of_mem (hall q)
    push Not at hall
    obtain ⟨q₀, hq₀⟩ := hall
    have hN₀ : (q₀ :: L).Nodup := List.nodup_cons.2 ⟨hq₀, hL⟩
    have hlen₀ : L.length + 1 ≤ p := by
      have := hN₀.length_le_card; simpa using this
    have ha : (Sum.inl q₀ : Fin p ⊕ Fin r) ∉ L.map Sum.inl := by
      simpa using hq₀
    obtain ⟨b, g, hb⟩ := H.step ha f
    obtain ⟨e, he⟩ : ∃ e, (p - L.length + 1) / 2 = e + 1 := ⟨(p - L.length + 1) / 2 - 1, by omega⟩
    have h2 : x ^ (e + 1) * τ (lp θ (L.map Sum.inl) * f) =
        ∑ q, x ^ e * τ (θ (Sum.inl q) * lp θ (Sum.inl q₀ :: L.map Sum.inl) * b q) +
          x ^ (e + 1) * τ (lp θ (Sum.inl q₀ :: L.map Sum.inl) * g) := by
      rw [pow_succ, mul_assoc, hb, mul_add, Finset.mul_sum]; ring
    rw [he, h2]
    refine dvd_add (Finset.dvd_sum fun q _ => ?_) ?_
    · by_cases hq : q ∈ q₀ :: L
      · rw [mul_lp_eq_zero H.comm (H.sq q) (by simpa using hq)]; simp
      · have hN₁ : (q :: q₀ :: L).Nodup := List.nodup_cons.2 ⟨hq, hN₀⟩
        have hlen₁ : L.length + 2 ≤ p := by
          have := hN₁.length_le_card
          simp only [List.length_cons, Fintype.card_fin] at this; omega
        have h3 := ih (p - (q :: q₀ :: L).length) (by simp; omega) (q :: q₀ :: L) le_rfl hN₁ (b q)
        have h4 : (p - (q :: q₀ :: L).length + 1) / 2 = e := by simp; omega
        rw [h4] at h3
        simpa [mul_assoc] using h3
    · have h3 := ih (p - (q₀ :: L).length) (by simp; omega) (q₀ :: L) le_rfl hN₀ g
      have h4 : (p - (q₀ :: L).length + 1) / 2 ≤ e + 1 := by simp; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h4
      rw [hd, pow_add, mul_right_comm]
      exact Dvd.dvd.mul_right (by simpa using h3) _

/-- **The count**: `x ^ N` divides `x ^ ⌈p / 2⌉ * τ 1`. -/
theorem CountData.dvd_one (H : CountData x N τ hat θ D) (hx : x ≠ 0) :
    x ^ N ∣ x ^ ((p + 1) / 2) * τ 1 := by
  simpa using H.dvd_partial hx p [] (by simp) List.nodup_nil 1

end JonesFitting
