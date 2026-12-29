import Weighted.Faces

/-!
# Two matrices with naturally isomorphic kernels have isomorphic cokernels

Lemma 2.1 of paper I in the form in which it is used: the isomorphism between the solutions of two
systems of linear equations is given by a relation that is preserved by linear maps.
-/

open Matrix Finset

namespace Weighted

universe u
variable {R : Type u} [CommRing R]

/-- The cokernel of the transpose of a matrix. -/
abbrev Cok {a b : Type} [Fintype a] (M : Matrix a b R) : Type u :=
  (b → R) ⧸ LinearMap.range Mᵀ.mulVecLin

section
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (M : Matrix a b R)

/-- The solution of the equations `M y = 0` with entries in the cokernel of the transpose. -/
def solU (j : b) : Cok M := Submodule.Quotient.mk (Pi.single j 1)

theorem mk_eq_sum (x : b → R) : (Submodule.Quotient.mk x : Cok M) = ∑ j, x j • solU M j := by
  have : x = ∑ j, x j • (Pi.single j (1 : R) : b → R) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  change (Submodule.mkQ _) _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

theorem act_solU : act M (solU M) = 0 := by
  classical
  funext s
  rw [act, ← mk_eq_sum M (fun j => M s j)]
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single s 1, ?_⟩
  ext j; simp

/-- Every solution of `M y = 0` in a module is the image of the universal one. -/
theorem exists_desc {U : Type u} [AddCommGroup U] [Module R U] (y : b → U) (hy : act M y = 0) :
    ∃ f : Cok M →ₗ[R] U, ∀ j, f (solU M j) = y j := by
  let g : (b → R) →ₗ[R] U := Fintype.linearCombination R y
  have hg : LinearMap.range Mᵀ.mulVecLin ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [g, Fintype.linearCombination_apply, mulVecLin_apply, mulVec, dotProduct, transpose_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := congrFun hy s
    simp only [act, Pi.zero_apply] at this
    simp only [mul_comm _ (x s), mul_smul, ← Finset.smul_sum, this, smul_zero]
  refine ⟨Submodule.liftQ _ g hg, fun j => ?_⟩
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  simp [g, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

theorem hom_ext_solU {U : Type*} [AddCommGroup U] [Module R U] (f g : Cok M →ₗ[R] U)
    (h : ∀ j, f (solU M j) = g (solU M j)) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H x => rw [mk_eq_sum]; simp [map_sum, h]
end

/-- If the solutions of `M y = 0` and of `N φ = 0` correspond to each other in every module, by a
relation that is preserved by linear maps, then the cokernels of the transposes are isomorphic. -/
theorem coker_iso {a b a' b' : Type} [Fintype a] [Fintype b] [DecidableEq b] [Fintype a'] [Fintype b']
    [DecidableEq b'] (M : Matrix a b R) (N : Matrix a' b' R)
    (Rel : ∀ (U : Type u) [AddCommGroup U] [Module R U], (b → U) → (b' → U) → Prop)
    (nat : ∀ (U V : Type u) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
      (f : U →ₗ[R] V) (y : b → U) (φ : b' → U), Rel U y φ → Rel V (fun j => f (y j)) (fun j => f (φ j)))
    (h₁ : ∀ (U : Type u) [AddCommGroup U] [Module R U] (y : b → U), act M y = 0 →
      ∃ φ, act N φ = 0 ∧ Rel U y φ)
    (h₂ : ∀ (U : Type u) [AddCommGroup U] [Module R U] (φ : b' → U), act N φ = 0 →
      ∃ y, act M y = 0 ∧ Rel U y φ)
    (u₁ : ∀ (U : Type u) [AddCommGroup U] [Module R U] (y : b → U) (φ φ' : b' → U),
      Rel U y φ → Rel U y φ' → φ = φ')
    (u₂ : ∀ (U : Type u) [AddCommGroup U] [Module R U] (y y' : b → U) (φ : b' → U),
      Rel U y φ → Rel U y' φ → y = y') :
    Nonempty (Cok M ≃ₗ[R] Cok N) := by
  obtain ⟨φ₁, hφ₁, r₁⟩ := h₁ _ (solU M) (act_solU M)
  obtain ⟨y₂, hy₂, r₂⟩ := h₂ _ (solU N) (act_solU N)
  obtain ⟨f, hf⟩ := exists_desc M y₂ hy₂
  obtain ⟨g, hg⟩ := exists_desc N φ₁ hφ₁
  have e₁ : ∀ j, f (φ₁ j) = solU N j := by
    have := nat _ _ f _ _ r₁
    simp only [hf] at this
    exact congrFun (u₁ _ _ _ _ this r₂)
  have e₂ : ∀ j, g (y₂ j) = solU M j := by
    have := nat _ _ g _ _ r₂
    simp only [hg] at this
    exact congrFun (u₂ _ _ _ _ this r₁)
  exact ⟨LinearEquiv.ofLinearMap f g
    (hom_ext_solU N _ _ fun j => by simp [hg, e₁]) (hom_ext_solU M _ _ fun j => by simp [hf, e₂])⟩

end Weighted
