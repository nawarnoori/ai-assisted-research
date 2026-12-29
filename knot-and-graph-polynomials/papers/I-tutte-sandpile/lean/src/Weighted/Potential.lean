import Weighted.Faces

/-!
# Harmonic functions and functions on all faces

A function `q` on all faces satisfies the rule of the paper if at each crossing in the gap `i`
`q_i(above) - q_i(below) = γ (q_{i+1} - q_{i-1})`. Its restriction to the shaded faces is harmonic, and
every harmonic function on the shaded faces arises in this way.
-/

open Finset

set_option linter.unusedSimpArgs false

namespace Weighted

variable {k n : ℕ} {R : Type*} [CommRing R] {U : Type*} [AddCommGroup U] [Module R U]

/-- The rule (30) of the paper for a function on the faces. -/
def Rule (i : Fin k → Fin n) (γ : Fin k → R) (q : ℕ → ℕ → U) : Prop :=
  ∀ m : Fin k, q (i m + 1) m - q (i m + 1) (m + 1) = γ m • (q (i m + 2) (m + 1) - q (i m) (m + 1))

/-- The constant terms of the weights `g`: `w` in an unshaded gap and `-1 / w` in a shaded gap. -/
def gam (i : Fin k → Fin n) (c : Bool) (w : Fin k → Rˣ) (m : Fin k) : R :=
  if (i m + 1 : ℕ).bodd = c then -((w m)⁻¹ : Rˣ) else (w m : R)

section ends
variable {T : Type*} (i : Fin k → Fin n) (c : Bool) (f : Vert i c → T) (q : ℕ → ℕ → T)
  (hf : ∀ j m hj hm hc, f (vtx i c j m hj hm hc) = q j m) (m : Fin k)
include hf

theorem src_shaded (h : (i m + 1 : ℕ).bodd = c) : f (src i c m) = q (i m + 1) m := by
  rw [src, dite_eq_left h, hf]
theorem tgt_shaded (h : (i m + 1 : ℕ).bodd = c) : f (tgt i c m) = q (i m + 1) (m + 1) := by
  rw [tgt, dite_eq_left h, hf]
theorem src_unshaded (h : ¬(i m + 1 : ℕ).bodd = c) : f (src i c m) = q (i m + 2) m := by
  rw [src, dite_eq_right h, hf]
theorem tgt_unshaded (h : ¬(i m + 1 : ℕ).bodd = c) : f (tgt i c m) = q (i m) m := by
  rw [tgt, dite_eq_right h, hf]
end ends

/-- The values of a function on the vertices, written as a function of gap and level. -/
def spread {T : Type*} [Zero T] (i : Fin k → Fin n) (c : Bool) (f : Vert i c → T) (j m : ℕ) : T :=
  if h : j < n + 2 ∧ m < k + 1 ∧ j.bodd = c then f (vtx i c j m h.1 h.2.1 h.2.2) else 0

theorem spread_eq {T : Type*} [Zero T] (i : Fin k → Fin n) (c : Bool) (f : Vert i c → T) (j m : ℕ)
    (hj hm hc) : f (vtx i c j m hj hm hc) = spread i c f j m := by
  rw [spread, dite_eq_left ⟨hj, hm, hc⟩]

theorem spread_isFace {T : Type*} [Zero T] (i : Fin k → Fin n) (c : Bool) (f : Vert i c → T) :
    IsFace i (spread i c f) where
  strip m j hj h := by
    by_cases hc : j.bodd = c
    · rw [← spread_eq i c f j m hj (by omega) hc, ← spread_eq i c f j (m + 1) hj (by omega) hc,
        vtx_strip i c m j hj h hc]
    · simp [spread, hc]
  close j hj := by
    by_cases hc : j.bodd = c
    · rw [← spread_eq i c f j 0 hj (by omega) hc, ← spread_eq i c f j k hj (by omega) hc,
        vtx_close i c j hj hc]
    · simp [spread, hc]

theorem bodd_two (j : ℕ) : (j + 2).bodd = j.bodd := by simp [Nat.bodd_succ]

theorem bodd_ne {j : ℕ} {c : Bool} : ¬ (j + 1).bodd = c ↔ j.bodd = c := by
  rw [Nat.bodd_succ]; cases j.bodd <;> cases c <;> simp

/-- The rule at one crossing in terms of the ends of its edge. -/
theorem Rule.current {i : Fin k → Fin n} {c : Bool} {w : Fin k → Rˣ} {q : ℕ → ℕ → U}
    (hr : Rule i (gam i c w) q) (hq : IsFace i q) {φ : Vert i c → U}
    (hφ : ∀ j m hj hm hc, φ (vtx i c j m hj hm hc) = q j m) (m : Fin k) :
    (w m : R) • (φ (src i c m) - φ (tgt i c m)) = if (i m + 1 : ℕ).bodd = c then
      -(q (i m + 2) m - q (i m) m) else q (i m + 1) m - q (i m + 1) (m + 1) := by
  have h := hr m
  rw [← hq.strip m (i m + 2) (by omega) (by omega), ← hq.strip m (i m) (by omega) (by omega), gam] at h
  split_ifs at h ⊢ with hc
  · rw [src_shaded i c φ q hφ m hc, tgt_shaded i c φ q hφ m hc, h, neg_smul, smul_neg, smul_smul,
      Units.mul_inv, one_smul]
  · rw [src_unshaded i c φ q hφ m hc, tgt_unshaded i c φ q hφ m hc, h]

/-- The restriction to the shaded faces is harmonic. -/
theorem Rule.harmonic {i : Fin k → Fin n} {c : Bool} {w : Fin k → Rˣ} {q : ℕ → ℕ → U}
    (hr : Rule i (gam i c w) q) (hq : IsFace i q) {φ : Vert i c → U}
    (hφ : ∀ j m hj hm hc, φ (vtx i c j m hj hm hc) = q j m) :
    Harmonic i c (fun m => (w m : R)) φ := by
  intro χ
  set Y := spread i c χ with hY
  have hYf : IsFace i Y := spread_isFace i c χ
  have hχ : ∀ j m hj hm hc, χ (vtx i c j m hj hm hc) = Y j m := spread_eq i c χ
  let θ : ℕ → ℕ → U := fun l m => if l.bodd = c then Y l m • q (l + 1) m else -(Y (l + 1) m • q l m)
  let Θ : ℕ → U := fun m => ∑ l ∈ range (n + 1), θ l m
  have key : ∀ m : Fin k, ((w m : R) * (χ (src i c m) - χ (tgt i c m))) • (φ (src i c m) - φ (tgt i c m)) =
      Θ (m + 1) - Θ m := by
    intro m
    have h1 : Θ (m + 1) - Θ m =
        (θ (i m) (m + 1) - θ (i m) m) + (θ (i m + 1) (m + 1) - θ (i m + 1) m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_add_of_mem (i m : ℕ) (i m + 1) (Finset.mem_range.2 (by omega))
        (Finset.mem_range.2 (by omega)) (by omega) ?_
      intro l hl hne
      rw [Finset.mem_range] at hl
      simp only [θ, ← hq.strip m l (by omega) (by omega), ← hq.strip m (l + 1) (by omega) (by omega),
        ← hYf.strip m l (by omega) (by omega), ← hYf.strip m (l + 1) (by omega) (by omega), sub_self]
    have hcur := hr.current hq hφ m
    rw [h1, mul_comm, mul_smul, hcur]
    have s0 := hq.strip m (i m) (by omega) (by omega)
    have s2 := hq.strip m (i m + 2) (by omega) (by omega)
    have t0 := hYf.strip m (i m) (by omega) (by omega)
    have t2 := hYf.strip m (i m + 2) (by omega) (by omega)
    by_cases hc : (i m + 1 : ℕ).bodd = c
    · have hc' : ¬ (i m : ℕ).bodd = c := fun h => (bodd_ne.2 h) hc
      simp only [θ, hc, hc', ite_true, ite_false, add_assoc, Nat.reduceAdd]
      rw [src_shaded i c χ Y hχ m hc, tgt_shaded i c χ Y hχ m hc, ← s0, ← s2]
      module
    · have hc' : (i m : ℕ).bodd = c := bodd_ne.1 hc
      simp only [θ, hc, hc', ite_true, ite_false, add_assoc, Nat.reduceAdd]
      rw [src_unshaded i c χ Y hχ m hc, tgt_unshaded i c χ Y hχ m hc, ← t0, ← t2]
      module
  rw [Finset.sum_congr rfl fun m _ => key m, Fin.sum_univ_eq_sum_range (fun m => Θ (m + 1) - Θ m) k,
    Finset.sum_range_sub, sub_eq_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  simp only [θ, hq.close l (by omega), hq.close (l + 1) (by omega), hYf.close l (by omega),
    hYf.close (l + 1) (by omega)]

/-- **Every harmonic function on the shaded faces extends to a function on all faces with the rule.**
The paper gets this from planar duality; here it is a direct computation in the closed braid. -/
theorem Harmonic.exists_rule {i : Fin k → Fin n} {c : Bool} {w : Fin k → Rˣ} {φ : Vert i c → U}
    (hφ : Harmonic i c (fun m => (w m : R)) φ) :
    ∃ q : ℕ → ℕ → U, IsFace i q ∧ Rule i (gam i c w) q ∧
      (∀ j m hj hm hc, φ (vtx i c j m hj hm hc) = q j m) ∧ q 0 k + q 1 k = 0 := by
  classical
  let δ : Fin k → U := fun m => φ (src i c m) - φ (tgt i c m)
  let z : Fin k → U := fun m => if (i m + 1 : ℕ).bodd = c then -((w m : R) • δ m) else (w m : R) • δ m
  let tail : ℕ → ℕ → U := fun j m => ∑ m' : Fin k, if m ≤ m' ∧ (i m' : ℕ) + 1 = j then z m' else 0
  have tail_last : ∀ j, tail j k = 0 := fun j =>
    Finset.sum_eq_zero fun m' _ => ite_eq_right (by omega)
  have tail_succ : ∀ j (m : Fin k), tail j m = tail j (m + 1) + if (i m : ℕ) + 1 = j then z m else 0 := by
    intro j m
    have : (if (i m : ℕ) + 1 = j then z m else 0) =
        ∑ m' : Fin k, if m' = m then (if (i m' : ℕ) + 1 = j then z m' else 0) else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    by_cases h1 : m' = m
    · subst h1; simp
    · have h2 : (m' : ℕ) ≠ m := fun h => h1 (Fin.ext h)
      have h3 : ((m : ℕ) ≤ m') ↔ ((m : ℕ) + 1 ≤ m') := by omega
      simp [h1, h3]
  -- an unshaded gap has total current zero
  have H1 : ∀ j : ℕ, ¬ j.bodd = c → tail j 0 = 0 := by
    intro j hj
    let Y : ℕ → ℕ → R := fun j' _ => if j < j' then 1 else 0
    obtain ⟨χ, hχ⟩ := IsFace.exists_fun (i := i) (q := Y) ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩ c
    rw [← hφ χ]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hc : (i m + 1 : ℕ).bodd = c
    · have : ¬ (i m : ℕ) + 1 = j := fun h => hj (h ▸ hc)
      rw [src_shaded i c χ Y hχ m hc, tgt_shaded i c χ Y hχ m hc]
      simp [this, Y]
    · have hc' : (i m : ℕ).bodd = c := bodd_ne.1 hc
      have : (i m : ℕ) ≠ j := fun h => hj (h ▸ hc')
      rw [src_unshaded i c χ Y hχ m hc, tgt_unshaded i c χ Y hχ m hc]
      by_cases h : (i m : ℕ) + 1 = j
      · have h1 : j < (i m : ℕ) + 2 := by omega
        have h2 : ¬ j < (i m : ℕ) := by omega
        have hz : z m = (w m : R) • δ m := ite_eq_right hc
        simp [h, Y, h1, h2, hz, δ]
      · by_cases h1 : j < (i m : ℕ)
        · have h2 : j < (i m : ℕ) + 2 := by omega
          simp [h, Y, h1, h2]
        · have h2 : ¬ j < (i m : ℕ) + 2 := by omega
          simp [h, Y, h1, h2]
  -- the constants for two crossings in the same shaded gap agree
  let K : Fin k → U := fun m => z m - tail (i m + 2) (m + 1) + tail (i m) (m + 1)
  have H2 : ∀ m₁ m₂ : Fin k, (i m₁ : ℕ) = i m₂ → (i m₁ + 1 : ℕ).bodd = c → m₁ < m₂ → K m₁ = K m₂ := by
    intro m₁ m₂ hi hc hlt
    have hlt' : (m₁ : ℕ) < m₂ := hlt
    let Y : ℕ → ℕ → R := fun j m => if j = i m₁ + 1 ∧ (m₁ : ℕ) + 1 ≤ m ∧ m ≤ m₂ then 1 else 0
    have hY : IsFace i Y := by
      refine ⟨fun m j _ hne => ?_, fun j _ => ?_⟩
      · by_cases hj : j = i m₁ + 1
        · have h1 : m ≠ m₁ := fun h => hne (by rw [hj, h])
          have h2 : m ≠ m₂ := fun h => hne (by rw [hj, h, hi])
          have h1' : (m : ℕ) ≠ m₁ := fun h => h1 (Fin.ext h)
          have h2' : (m : ℕ) ≠ m₂ := fun h => h2 (Fin.ext h)
          have : ((m₁ : ℕ) + 1 ≤ m ∧ (m : ℕ) ≤ m₂) ↔ ((m₁ : ℕ) + 1 ≤ m + 1 ∧ (m : ℕ) + 1 ≤ m₂) := by omega
          simp only [Y, this]
        · simp [Y, hj]
      · have h1 : ¬ ((m₁ : ℕ) + 1 ≤ 0 ∧ 0 ≤ (m₂ : ℕ)) := by omega
        have h2 : ¬ ((m₁ : ℕ) + 1 ≤ k ∧ k ≤ (m₂ : ℕ)) := by omega
        simp only [Y, h1, h2, and_false]
    obtain ⟨χ, hχ⟩ := hY.exists_fun c
    have h0 := hφ χ
    have hpt : ∀ m : Fin k, ((w m : R) * (χ (src i c m) - χ (tgt i c m))) • (φ (src i c m) - φ (tgt i c m)) =
        (if m = m₁ then z m else 0) - (if m = m₂ then z m else 0) +
        ((if (m₁ : ℕ) + 1 ≤ m ∧ (i m : ℕ) + 1 = i m₁ then z m else 0) -
          (if (m₂ : ℕ) + 1 ≤ m ∧ (i m : ℕ) + 1 = i m₁ then z m else 0)) -
        ((if (m₁ : ℕ) + 1 ≤ m ∧ (i m : ℕ) + 1 = i m₁ + 2 then z m else 0) -
          (if (m₂ : ℕ) + 1 ≤ m ∧ (i m : ℕ) + 1 = i m₁ + 2 then z m else 0)) := by
      intro m
      change ((w m : R) * _) • δ m = _
      by_cases hcm : (i m + 1 : ℕ).bodd = c
      · rw [src_shaded i c χ Y hχ m hcm, tgt_shaded i c χ Y hχ m hcm]
        have e1 : ¬ (i m : ℕ) + 1 = i m₁ := fun h => bodd_ne.2 (h ▸ hcm) hc
        have e2 : ¬ (i m : ℕ) + 1 = i m₁ + 2 := fun h => by
          rw [h, bodd_two] at hcm; exact bodd_ne.2 hcm hc
        have hz : z m = -((w m : R) • δ m) := ite_eq_left hcm
        simp only [e1, e2, and_false, ite_false, sub_self, add_zero, sub_zero, Y]
        by_cases hj : (i m : ℕ) = i m₁
        · by_cases h1 : m = m₁
          · subst h1
            have h2 : m ≠ m₂ := ne_of_lt hlt
            have a1 : ¬ ((m : ℕ) + 1 ≤ m ∧ (m : ℕ) ≤ m₂) := by omega
            have a2 : ((m : ℕ) + 1 ≤ m + 1 ∧ (m : ℕ) + 1 ≤ m₂) := by omega
            simp [h2, a1, a2, hz]
          · by_cases h2 : m = m₂
            · subst h2
              have a1 : ((m₁ : ℕ) + 1 ≤ m ∧ (m : ℕ) ≤ m) := by omega
              have a2 : ¬ ((m₁ : ℕ) + 1 ≤ m + 1 ∧ (m : ℕ) + 1 ≤ m) := by omega
              simp [h1, hj, a1, a2, hz]
            · have h1' : (m : ℕ) ≠ m₁ := fun h => h1 (Fin.ext h)
              have h2' : (m : ℕ) ≠ m₂ := fun h => h2 (Fin.ext h)
              have : ((m₁ : ℕ) + 1 ≤ m ∧ (m : ℕ) ≤ m₂) ↔ ((m₁ : ℕ) + 1 ≤ m + 1 ∧ (m : ℕ) + 1 ≤ m₂) := by
                omega
              simp only [h1, h2, this, sub_self, mul_zero, zero_smul, ite_false]
        · have h1 : m ≠ m₁ := fun h => hj (by rw [h])
          have h2 : m ≠ m₂ := fun h => hj (by rw [h, hi])
          simp [hj, h1, h2]
      · rw [src_unshaded i c χ Y hχ m hcm, tgt_unshaded i c χ Y hχ m hcm]
        have h1 : m ≠ m₁ := fun h => hcm (by rw [h]; exact hc)
        have h2 : m ≠ m₂ := fun h => hcm (by rw [h, ← hi]; exact hc)
        have hz : z m = (w m : R) • δ m := ite_eq_right hcm
        simp only [h1, h2, ite_false, sub_self, zero_add, Y, hz]
        by_cases e1 : (i m : ℕ) + 1 = i m₁
        · have e2 : ¬ (i m : ℕ) + 1 = i m₁ + 2 := by omega
          have e3 : (i m : ℕ) + 2 = i m₁ + 1 := by omega
          have e4 : ¬ (i m : ℕ) = i m₁ + 1 := by omega
          simp only [e1, e2, e3, e4, and_true, true_and, and_false, false_and, ite_false, sub_zero]
          by_cases a : (m₁ : ℕ) + 1 ≤ m
          · by_cases b : (m : ℕ) ≤ m₂
            · have b' : ¬ (m₂ : ℕ) + 1 ≤ m := by omega
              simp [a, b, b']
            · have b' : (m₂ : ℕ) + 1 ≤ m := by omega
              simp [a, b, b']
          · have b' : ¬ (m₂ : ℕ) + 1 ≤ m := by omega
            simp [a, b']
        · by_cases e2 : (i m : ℕ) + 1 = i m₁ + 2
          · have e3 : ¬ (i m : ℕ) + 2 = i m₁ + 1 := by omega
            have e4 : (i m : ℕ) = i m₁ + 1 := by omega
            have e5 : ¬ (i m₁ : ℕ) + 2 = i m₁ := by omega
            simp only [e2, e3, e4, e5, and_true, true_and, and_false, false_and, ite_false, sub_zero,
              zero_sub, sub_self]
            by_cases a : (m₁ : ℕ) + 1 ≤ m
            · by_cases b : (m : ℕ) ≤ m₂
              · have b' : ¬ (m₂ : ℕ) + 1 ≤ m := by omega
                simp [a, b, b']
              · have b' : (m₂ : ℕ) + 1 ≤ m := by omega
                simp [a, b, b']
            · have b' : ¬ (m₂ : ℕ) + 1 ≤ m := by omega
              simp [a, b']
          · have e3 : ¬ (i m : ℕ) + 2 = i m₁ + 1 := by omega
            have e4 : ¬ (i m : ℕ) = i m₁ + 1 := by omega
            simp [e1, e2, e3, e4]
    rw [Finset.sum_congr rfl fun m _ => hpt m] at h0
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h0
    change z m₁ - tail (i m₁ + 2) (m₁ + 1) + tail (i m₁) (m₁ + 1) =
      z m₂ - tail (i m₂ + 2) (m₂ + 1) + tail (i m₂) (m₂ + 1)
    rw [← hi, ← sub_eq_zero, ← h0]
    simp only [tail]
    abel
  have H3 : ∀ m₁ m₂ : Fin k, (i m₁ : ℕ) = i m₂ → (i m₁ + 1 : ℕ).bodd = c → K m₁ = K m₂ := by
    intro m₁ m₂ hi hc
    rcases lt_trichotomy m₁ m₂ with h | h | h
    · exact H2 _ _ hi hc h
    · rw [h]
    · exact (H2 _ _ hi.symm (by rw [← hi]; exact hc) h).symm
  let κ : ℕ → U := fun j => if h : ∃ m, (i m : ℕ) + 1 = j then K h.choose else 0
  have hκ : ∀ m : Fin k, (i m + 1 : ℕ).bodd = c → κ (i m + 1) = K m := by
    intro m hc
    have h : ∃ m', (i m' : ℕ) + 1 = i m + 1 := ⟨m, rfl⟩
    simp only [κ]
    rw [dite_eq_left h]
    have h1 := h.choose_spec
    exact H3 _ _ (by omega) (by rw [h1]; exact hc)
  let cst : ℕ → U := fun j => ∑ j' ∈ range j, if j'.bodd = c then κ j' else 0
  have hcst : ∀ m : Fin k, (i m + 1 : ℕ).bodd = c → cst (i m + 2) = cst (i m) + K m := by
    intro m hc
    have hc' : ¬ (i m : ℕ).bodd = c := fun h => (bodd_ne.2 h) hc
    simp only [cst]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ite_eq_left hc, ite_eq_right hc', add_zero, hκ m hc]
  let P := spread i c φ
  have hP : IsFace i P := spread_isFace i c φ
  have hPφ : ∀ j m hj hm hc, φ (vtx i c j m hj hm hc) = P j m := spread_eq i c φ
  let c₀ : U := if (0 : ℕ).bodd = c then -cst 1 - P 0 k else -cst 0 - P 1 k
  let q : ℕ → ℕ → U := fun j m => if j.bodd = c then P j m else c₀ + cst j + tail j m
  refine ⟨q, ⟨fun m j hj hne => ?_, fun j hj => ?_⟩, fun m => ?_, fun j m hj hm hc => ?_, ?_⟩
  · by_cases hc : j.bodd = c
    · simp only [q, hc, ite_true]; exact hP.strip m j hj hne
    · simp only [q, hc, ite_false, tail_succ j m, hne.symm, add_zero]
  · by_cases hc : j.bodd = c
    · simp only [q, hc, ite_true]; exact hP.close j hj
    · simp only [q, hc, ite_false, tail_last, H1 j hc]
  · by_cases hc : (i m + 1 : ℕ).bodd = c
    · have hc' : ¬ (i m : ℕ).bodd = c := fun h => (bodd_ne.2 h) hc
      have hc2 : ¬ (i m + 2 : ℕ).bodd = c := by rw [bodd_two]; exact hc'
      simp only [q, hc, hc', hc2, ite_true, ite_false, gam, hcst m hc, K]
      rw [← src_shaded i c φ P hPφ m hc, ← tgt_shaded i c φ P hPφ m hc]
      have hz : z m = -((w m : R) • δ m) := ite_eq_left hc
      have : c₀ + (cst (i m) + (z m - tail (i m + 2) (m + 1) + tail (i m) (m + 1))) +
          tail (i m + 2) (m + 1) - (c₀ + cst (i m) + tail (i m) (m + 1)) = z m := by abel
      rw [this, hz, neg_smul, smul_neg, neg_neg, smul_smul, Units.inv_mul, one_smul]
    · have hc' : (i m : ℕ).bodd = c := bodd_ne.1 hc
      have hc2 : (i m + 2 : ℕ).bodd = c := by rw [bodd_two]; exact hc'
      simp only [q, hc, hc', hc2, ite_true, ite_false, gam, tail_succ (i m + 1) m]
      rw [← hP.strip m (i m + 2) (by omega) (by omega), ← hP.strip m (i m) (by omega) (by omega),
        ← src_unshaded i c φ P hPφ m hc, ← tgt_unshaded i c φ P hPφ m hc]
      have hz : z m = (w m : R) • δ m := ite_eq_right hc
      rw [hz]; simp only [δ]; abel
  · simp only [q, hc, ite_true]; exact hPφ j m hj hm hc
  · by_cases hc : (0 : ℕ).bodd = c
    · have hc1 : ¬ (1 : ℕ).bodd = c := bodd_ne.2 hc
      simp only [q, hc, hc1, ite_true, ite_false, c₀, tail_last]; abel
    · have hc1 : (1 : ℕ).bodd = c := by by_contra h; exact hc (bodd_ne.1 h)
      simp only [q, hc, hc1, ite_true, ite_false, c₀, tail_last]; abel

end Weighted
