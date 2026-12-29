import JonesFitting.Grassmann
import JonesFitting.Count

/-!
# The order of the pole of an exponential

The count in the proof of Theorem 1 as it is written in the paper. If every monomial of `G` contains at least
two of `2 k` chosen odd elements, then `G ^ (k + 1) = 0`, and `x ^ k exp (x⁻¹ G + E)` has no pole.
The proof of the main theorem in `Slice.lean` does not use this file.
-/

open ExteriorAlgebra

namespace JonesFitting

section pigeonhole

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*}
  (θ : ι → ExteriorAlgebra R M)

/-- The span of the elements that contain at least `s` factors from the family `θ`. -/
def many (s : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  Submodule.span R {b | ∃ (L : List ι) (c : ExteriorAlgebra R M), L.length = s ∧ b = lp θ L * c}

variable {θ}

theorem many_mul (hθ : ∀ i, hat (θ i) = -θ i) {s s' : ℕ} {b c : ExteriorAlgebra R M}
    (hb : b ∈ many θ s) (hc : c ∈ many θ s') : b * c ∈ many θ (s + s') := by
  induction hb using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul r a _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1
  | mem b hb =>
    obtain ⟨L, d, hL, rfl⟩ := hb
    induction hc using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul r a _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
    | mem c hc =>
      obtain ⟨L', d', hL', rfl⟩ := hc
      -- move `d` past the factors of `L'`
      have h1 : ∀ (L' : List ι) (d : ExteriorAlgebra R M), ∃ d₁, d * lp θ L' = lp θ L' * d₁ := by
        intro L'
        induction L' with
        | nil => exact fun d => ⟨d, by simp⟩
        | cons a L' ih =>
          intro d
          obtain ⟨d₁, h⟩ := ih (hat d)
          refine ⟨d₁, ?_⟩
          have h2 := odd_mul (hθ a) (hat d)
          rw [hat_hat] at h2
          rw [lp_cons, ← mul_assoc, ← h2, mul_assoc, h, mul_assoc]
      obtain ⟨d₁, h⟩ := h1 L' d
      refine Submodule.subset_span ⟨L ++ L', d₁ * d', by simp [hL, hL'], ?_⟩
      have h2 : lp θ (L ++ L') = lp θ L * lp θ L' := by simp [lp]
      rw [h2, mul_assoc, ← mul_assoc d, h]; simp only [mul_assoc]

theorem many_eq_bot [Fintype ι] (hθ : ∀ i, hat (θ i) = -θ i) (h0 : ∀ i, θ i * θ i = 0) {s : ℕ}
    (hs : Fintype.card ι < s) : many θ s = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro _ ⟨L, c, hL, rfl⟩
  have h1 : ∀ L : List ι, ¬ L.Nodup → lp θ L = 0 := by
    intro L
    induction L with
    | nil => intro h; exact absurd List.nodup_nil h
    | cons a L ih =>
      intro h
      rw [List.nodup_cons, not_and_or, not_not] at h
      rcases h with h | h
      · rw [lp_cons]
        exact mul_lp_eq_zero (fun a b => odd_anticomm (hθ a) (hθ b)) (h0 a) h
      · rw [lp_cons, ih h, mul_zero]
  rw [h1 L fun h => by have := h.length_le_card; omega, zero_mul]

/-- If every term of `G` contains at least two of `2 k` odd elements, then `G ^ (k + 1) = 0`. -/
theorem pow_eq_zero_of_many [Fintype ι] (hθ : ∀ i, hat (θ i) = -θ i) (h0 : ∀ i, θ i * θ i = 0)
    {k : ℕ} (hk : Fintype.card ι ≤ 2 * k) {G : ExteriorAlgebra R M} (hG : G ∈ many θ 2) :
    G ^ (k + 1) = 0 := by
  have h1 : ∀ j, G ^ j ∈ many θ (2 * j) := by
    intro j
    induction j with
    | zero => exact Submodule.subset_span ⟨[], 1, rfl, by simp⟩
    | succ j ih => rw [pow_succ, Nat.mul_succ]; exact many_mul hθ ih hG
  have h2 := h1 (k + 1)
  rwa [many_eq_bot hθ h0 (by omega), Submodule.mem_bot] at h2

end pigeonhole

/-- **The pole of the exponential.** `𝓛` is a ring in which `x` is invertible (for example the Laurent series
over a Grassmann algebra) and `B` the subring of the elements without a pole. If `G ^ (k + 1) = 0`, then
`x ^ k exp (x⁻¹ G + E)` lies in `B`: the pole has order at most `k`. -/
theorem pow_mul_exp_mem {𝓛 : Type*} [Ring 𝓛] [Algebra ℚ 𝓛] (B : Subalgebra ℚ 𝓛) {x y G E : 𝓛} {k : ℕ}
    (hxy : x * y = 1) (hx : x ∈ B) (hG : G ∈ B) (hE : E ∈ B) (hyG : Commute y G) (hyE : Commute y E)
    (hGE : Commute G E) (hGk : G ^ (k + 1) = 0) (hEn : IsNilpotent E) :
    x ^ k * IsNilpotent.exp (y * G + E) ∈ B := by
  have h1 : (y * G) ^ (k + 1) = 0 := by rw [hyG.mul_pow, hGk, mul_zero]
  have h2 : Commute (y * G) E := hyE.mul_left hGE
  rw [IsNilpotent.exp_add_of_commute h2 ⟨_, h1⟩ hEn, ← mul_assoc]
  have hexp : ∀ {a : 𝓛}, a ∈ B → IsNilpotent a → IsNilpotent.exp a ∈ B := by
    intro a ha _
    rw [IsNilpotent.exp]
    exact B.sum_mem fun i _ => B.smul_mem (B.pow_mem ha i) _
  refine B.mul_mem ?_ (hexp hE hEn)
  rw [IsNilpotent.exp_eq_sum h1, Finset.mul_sum]
  refine B.sum_mem fun i hi => ?_
  have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
  rw [mul_smul_comm]
  refine B.smul_mem ?_ _
  have h3 : x ^ k * (y * G) ^ i = x ^ (k - i) * G ^ i := by
    have h4 : ∀ i : ℕ, x ^ i * y ^ i = 1 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc x y, hxy, one_mul, ih]
    rw [hyG.mul_pow, ← mul_assoc]
    nth_rewrite 1 [show k = (k - i) + i by omega]
    rw [pow_add, mul_assoc (x ^ (k - i)), h4, mul_one]
  rw [h3]
  exact B.mul_mem (B.pow_mem hx _) (B.pow_mem hG _)

end JonesFitting
