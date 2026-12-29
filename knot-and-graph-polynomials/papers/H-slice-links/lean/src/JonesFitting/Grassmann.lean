import Mathlib
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Facts on Grassmann algebras

The filtration by powers of the generators, its nilpotence, and a criterion for an endomorphism to
be surjective: it is enough that this holds in degree one up to terms of degree at least two.
-/

open ExteriorAlgebra

namespace JonesFitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The grade involution: `-1` on the generators. -/
abbrev hat : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))

@[simp] theorem hat_ι (m : M) : hat (ι R m) = -ι R m := CliffordAlgebra.involute_ι m

theorem hat_hat (b : ExteriorAlgebra R M) : hat (hat b) = b := CliffordAlgebra.involute_involute b

/-- An odd element supercommutes with everything. -/
theorem odd_mul {o : ExteriorAlgebra R M} (ho : hat o = -o) (b : ExteriorAlgebra R M) :
    o * b = hat b * o := by
  induction b using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι v =>
    have h := ι_mul_eq_involute_mul v o
    change ι R v * o = hat o * ι R v at h
    rw [ho] at h
    rw [hat_ι, neg_mul, h, neg_mul, neg_neg]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, map_mul, mul_assoc]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]

/-- An even element commutes with everything. -/
theorem even_mul {c : ExteriorAlgebra R M} (hc : hat c = c) (b : ExteriorAlgebra R M) :
    c * b = b * c := by
  induction b using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r c).symm
  | ι v =>
    have h := ι_mul_eq_involute_mul v c
    change ι R v * c = hat c * ι R v at h
    rw [hc] at h; exact h.symm
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | add x y hx hy => rw [mul_add, hx, hy, add_mul]

theorem odd_anticomm {o o' : ExteriorAlgebra R M} (ho : hat o = -o) (ho' : hat o' = -o') :
    o * o' = -(o' * o) := by rw [odd_mul ho, ho', neg_mul]

/-! ### The filtration -/

variable (R M) in
/-- The elements that are sums of products with at least `k` generators. -/
def fil (k : ℕ) : Submodule R (ExteriorAlgebra R M) := LinearMap.range (ι R (M := M)) ^ k * ⊤

theorem fil_zero : fil R M 0 = ⊤ := by
  rw [fil, pow_zero]; exact one_mul _

theorem fil_succ_le (k : ℕ) : fil R M (k + 1) ≤ fil R M k := by
  rw [fil, fil, pow_succ, mul_assoc]
  exact mul_le_mul' le_rfl le_top

theorem fil_antitone : Antitone (fil R M) := antitone_nat_of_succ_le fil_succ_le

theorem top_mul_range_le :
    (⊤ : Submodule R (ExteriorAlgebra R M)) * LinearMap.range (ι R (M := M)) ≤
      LinearMap.range (ι R (M := M)) * ⊤ := by
  refine Submodule.mul_le.2 ?_
  rintro b - _ ⟨v, rfl⟩
  have h := ι_mul_eq_involute_mul v (hat b)
  change ι R v * hat b = hat (hat b) * ι R v at h
  rw [hat_hat] at h
  rw [← h]
  exact Submodule.mul_mem_mul ⟨v, rfl⟩ trivial

theorem top_mul_pow_le (k : ℕ) :
    (⊤ : Submodule R (ExteriorAlgebra R M)) * LinearMap.range (ι R (M := M)) ^ k ≤
      fil R M k := by
  induction k with
  | zero => rw [fil_zero]; exact le_top
  | succ k ih =>
    calc _ = (⊤ * LinearMap.range (ι R (M := M)) ^ k) * LinearMap.range (ι R (M := M)) := by
            rw [pow_succ, mul_assoc]
      _ ≤ (LinearMap.range (ι R (M := M)) ^ k * ⊤) * LinearMap.range (ι R (M := M)) :=
            mul_le_mul' ih le_rfl
      _ ≤ LinearMap.range (ι R (M := M)) ^ k * (LinearMap.range (ι R (M := M)) * ⊤) := by
            rw [mul_assoc]; exact mul_le_mul' le_rfl top_mul_range_le
      _ = _ := by rw [fil, pow_succ, mul_assoc]

theorem fil_mul_mem {j k : ℕ} {b c : ExteriorAlgebra R M} (hb : b ∈ fil R M j)
    (hc : c ∈ fil R M k) : b * c ∈ fil R M (j + k) := by
  have h : fil R M j * fil R M k ≤ fil R M (j + k) := by
    calc fil R M j * fil R M k = LinearMap.range (ι R (M := M)) ^ j *
          (⊤ * LinearMap.range (ι R (M := M)) ^ k) * ⊤ := by simp only [fil, mul_assoc]
      _ ≤ LinearMap.range (ι R (M := M)) ^ j * fil R M k * ⊤ :=
          mul_le_mul' (mul_le_mul' le_rfl (top_mul_pow_le k)) le_rfl
      _ = LinearMap.range (ι R (M := M)) ^ (j + k) * (⊤ * ⊤) := by
          simp only [fil, pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul' le_rfl le_top
  exact h (Submodule.mul_mem_mul hb hc)

theorem ι_mem_fil (v : M) : ι R v ∈ fil R M 1 := by
  rw [← mul_one (ι R v), fil, pow_one]
  exact Submodule.mul_mem_mul ⟨v, rfl⟩ trivial

theorem fil_eq_bot [Module.Free R M] [Module.Finite R M] {k : ℕ} (hk : Module.finrank R M < k) :
    fil R M k = ⊥ := by
  have h : LinearMap.range (ι R (M := M)) ^ k = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun b hb => ?_
    exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt k hk ⟨b, hb⟩)
  rw [fil, h, Submodule.bot_mul]

/-- An algebra map that sends the generators to `fil 1` respects the filtration. -/
theorem map_mem_fil {h : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M}
    (h1 : ∀ v, h (ι R v) ∈ fil R M 1) {k : ℕ} {b : ExteriorAlgebra R M} (hb : b ∈ fil R M k) :
    h b ∈ fil R M k := by
  have hle : (fil R M k).map h.toLinearMap ≤ fil R M k := by
    have h2 : (LinearMap.range (ι R (M := M))).map h.toLinearMap ≤ fil R M 1 := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact h1 v
    have h3 : ∀ k, (LinearMap.range (ι R (M := M)) ^ k).map h.toLinearMap ≤ fil R M k := by
      intro k
      induction k with
      | zero => rw [fil_zero]; exact le_top
      | succ k ih =>
        rw [pow_succ, Submodule.map_mul]
        refine Submodule.mul_le.2 fun a ha b hb => fil_mul_mem (ih ha) (h2 hb)
    rw [fil, Submodule.map_mul]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have := fil_mul_mem (k := 0) (h3 k ha) (show b ∈ fil R M 0 by rw [fil_zero]; trivial)
    simpa [fil] using this
  exact hle ⟨b, hb, rfl⟩

/-- **A criterion for surjectivity.** If an algebra endomorphism of a Grassmann algebra reaches every
generator up to terms of degree at least two, it is surjective. -/
theorem surjective_of_fil [Module.Free R M] [Module.Finite R M]
    (h : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M)
    (h1 : ∀ v, ∃ b, h b - ι R v ∈ fil R M 2) : Function.Surjective h := by
  have h2 : ∀ k, ∀ b ∈ LinearMap.range (ι R (M := M)) ^ k, ∃ b', h b' - b ∈ fil R M (k + 1) := by
    intro k b hb
    induction hb using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨algebraMap R _ r, by simp⟩
    | add x y i hx hy ihx ihy =>
      obtain ⟨x', hx'⟩ := ihx
      obtain ⟨y', hy'⟩ := ihy
      refine ⟨x' + y', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx' hy'
    | mem_mul m hm i x hx ih =>
      obtain ⟨v, rfl⟩ := hm
      obtain ⟨x', hx'⟩ := ih
      obtain ⟨b, hb⟩ := h1 v
      refine ⟨b * x', ?_⟩
      have hxi : x ∈ fil R M i := by
        rw [← mul_one x]; exact Submodule.mul_mem_mul hx trivial
      have hx'' : h x' ∈ fil R M i := by
        rw [← sub_add_cancel (h x') x]
        exact Submodule.add_mem _ (fil_succ_le _ hx') hxi
      have e : h (b * x') - ι R v * x = (h b - ι R v) * h x' + ι R v * (h x' - x) := by
        rw [map_mul]; noncomm_ring
      rw [e]
      refine Submodule.add_mem _ ?_ ?_
      · have := fil_mul_mem hb hx''; rwa [show 2 + i = i + 1 + 1 by omega] at this
      · have := fil_mul_mem (ι_mem_fil v) hx'; rwa [show 1 + (i + 1) = i + 1 + 1 by omega] at this
  have h3 : ∀ k, fil R M k ≤ LinearMap.range h.toLinearMap ⊔ fil R M (k + 1) := by
    intro k b hb
    -- an element of `fil k` is a sum of products `a * c` with `a` a product of `k` generators
    have h4 : fil R M k ≤ LinearMap.range (ι R (M := M)) ^ k ⊔ fil R M (k + 1) := by
      rw [fil]
      refine Submodule.mul_le.2 fun a ha c _ => ?_
      induction c using CliffordAlgebra.right_induction with
      | algebraMap r =>
        rw [← Algebra.commutes, ← Algebra.smul_def]
        exact Submodule.mem_sup_left (Submodule.smul_mem _ _ ha)
      | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ (hx trivial) (hy trivial)
      | mul_ι v x _ =>
        refine Submodule.mem_sup_right ?_
        have h5 : a * x ∈ fil R M k := Submodule.mul_mem_mul ha trivial
        rw [← mul_assoc]
        exact fil_mul_mem h5 (ι_mem_fil v)
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (h4 hb)
    obtain ⟨a', ha'⟩ := h2 k a ha
    refine Submodule.mem_sup.2 ⟨h a', ⟨a', rfl⟩, c - (h a' - a), Submodule.sub_mem _ hc ha', ?_⟩
    abel
  have h6 : ∀ k, (⊤ : Submodule R (ExteriorAlgebra R M)) ≤
      LinearMap.range h.toLinearMap ⊔ fil R M k := by
    intro k
    induction k with
    | zero => rw [fil_zero]; exact le_sup_right
    | succ k ih => exact ih.trans (sup_le le_sup_left (h3 k))
  have h7 := h6 (Module.finrank R M + 1)
  rw [fil_eq_bot (Nat.lt_succ_self _), sup_bot_eq] at h7
  exact fun b => h7 trivial

end JonesFitting
