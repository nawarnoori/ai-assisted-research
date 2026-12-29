import Mathlib

/-!
# Automorphisms that act trivially on the quotients of a filtration

If an abelian group is killed by a power of `p`, then the automorphisms that act trivially on the
quotients of a finite filtration form a `p`-group. In the paper `p = 2`.
-/

namespace JonesFitting

variable {A : Type*} [AddCommGroup A] {p e m : ℕ} {F : ℕ → AddSubgroup A}

/-- One automorphism: some power `p ^ k` of it is the identity. -/
theorem pow_eq_one_of_filtration (hF : Antitone F) (h0 : F 0 = ⊤) (hm : F m = ⊥)
    (hA : ∀ a : A, p ^ e • a = 0) (g : A ≃ₗ[ℤ] A) (hg : ∀ i, ∀ a ∈ F i, g a - a ∈ F (i + 1)) :
    g ^ (p ^ (e * m)) = 1 := by
  -- the power `p ^ (e j)` moves the filtration by `j + 1` steps
  have key : ∀ j, ∀ i, ∀ a ∈ F i, (g ^ (p ^ (e * j))) a - a ∈ F (i + j + 1) := by
    intro j
    induction j with
    | zero => intro i a ha; simpa using hg i a ha
    | succ j ih =>
      set h := g ^ (p ^ (e * j)) with hh
      intro i a ha
      have h1 : ∀ s : ℕ, (h ^ s) a - a - s • (h a - a) ∈ F (i + (j + 1) + 1) := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          have h2 : h (h a - a) - (h a - a) ∈ F (i + (j + 1) + 1) :=
            hF (by omega) (ih _ _ (ih i a ha))
          have h3 : h ((h ^ s) a - a - s • (h a - a)) ∈ F (i + (j + 1) + 1) := by
            have := (F _).add_mem (hF (show i + (j + 1) + 1 ≤ i + (j + 1) + 1 + j + 1 by omega)
              (ih _ _ ihs)) ihs
            rwa [sub_add_cancel] at this
          have h4 := (F _).add_mem h3 ((F _).nsmul_mem h2 s)
          have h5 : (h ^ (s + 1)) a = h ((h ^ s) a) := by rw [pow_succ']; rfl
          rw [h5]
          convert h4 using 1
          simp only [map_sub, map_nsmul, smul_sub, add_smul, one_smul]; abel
      have h6 := h1 (p ^ e)
      rw [hA, sub_zero, hh, ← pow_mul, ← pow_add] at h6
      rwa [show e * (j + 1) = e * j + e by ring]
  refine LinearEquiv.ext fun a => ?_
  have h1 := hF (show m ≤ 0 + m + 1 by omega) (key m 0 a (by rw [h0]; trivial))
  rw [hm, AddSubgroup.mem_bot] at h1
  exact sub_eq_zero.1 h1

/-- **The statement used in Lemma 4.** A group of automorphisms of an abelian group that is killed by
`p ^ e`, all of which act trivially on the quotients of a finite filtration, is a `p`-group. (The
automorphisms of an abelian group are written as its ℤ-linear automorphisms.) -/
theorem isPGroup_of_filtration (hF : Antitone F) (h0 : F 0 = ⊤) (hm : F m = ⊥)
    (hA : ∀ a : A, p ^ e • a = 0) (G : Subgroup (A ≃ₗ[ℤ] A))
    (hG : ∀ g ∈ G, ∀ i, ∀ a ∈ F i, g a - a ∈ F (i + 1)) : IsPGroup p G := fun g =>
  ⟨e * m, Subtype.ext (pow_eq_one_of_filtration hF h0 hm hA g.1 (hG g.1 g.2))⟩

end JonesFitting
