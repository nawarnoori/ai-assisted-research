import JonesFitting.Meridians

/-!
# Audit: the hypotheses of `order_eq_of_condM` hold for a braid with crossings

The word `σ₁³` on three strands. Its closure is the split union of a trefoil and an unknot. The strands have the
meridians `a, a, b` in the free group on `a, b`.
-/

open TauCeti TauCeti.KnotTheory JonesFitting.Super

namespace JonesFitting

set_option autoImplicit false

/-- The word `σ₁³` on three strands. -/
def auditWord : BraidWord (2 + 1) := [(0, 1), (0, 1), (0, 1)]

/-- The meridians `a, a, b`; the unused places have the value `a`. -/
def auditSeq (i : ℕ) : FreeGroup (Fin 2) := if i = 2 then FreeGroup.of 1 else FreeGroup.of 0

/-- The chosen strands are the first and the third one. -/
def auditIdx {k : ℕ} (j : Fin (k + 1)) : ℕ := if (j : ℕ) = 0 then 0 else 2

theorem auditAct : grpAct 0 1 auditSeq = auditSeq := by
  funext m
  unfold grpAct
  by_cases h0 : m = 0
  · subst h0; simp [auditSeq]
  · by_cases h1 : m = 0 + 1
    · subst h1; simp [auditSeq]
    · rw [if_neg h0, if_neg h1]

theorem audit_closed : grpWord auditSeq auditWord = auditSeq := by
  change grpAct 0 1 (grpAct 0 1 (grpAct 0 1 auditSeq)) = auditSeq
  rw [auditAct, auditAct, auditAct]

theorem audit_components : numComponents auditWord = 2 := by
  have h1 : BraidGroup.permHom (2 + 1) auditWord.toBraid =
      BraidGroup.permHom (2 + 1) (BraidGroup.strandIncl (BraidGroup.strandIncl 1 * BraidGroup.sigma (Fin.last 0))) := by
    simp only [auditWord, BraidWord.toBraid_cons, BraidWord.toBraid_nil, map_mul, map_one, one_mul, mul_one,
      Units.val_one, zpow_one, BraidGroup.strandIncl_sigma, BraidGroup.permHom_sigma]
    decide
  have h2 : numComponents auditWord = MarkovBraid.componentCount
      ⟨2, BraidGroup.strandIncl (BraidGroup.strandIncl 1 * BraidGroup.sigma (Fin.last 0))⟩ := by
    unfold numComponents MarkovBraid.componentCount
    exact congrArg _ h1
  rw [h2, componentCount_strandIncl, MarkovBraid.componentCount_stabilize, MarkovBraid.componentCount_one]

theorem audit_linkData : LinkData auditWord (FreeGroup (Fin 2)) auditSeq 1 auditIdx where
  closed := audit_closed
  idx_zero := rfl
  idx_le j := by unfold auditIdx; split_ifs <;> omega
  conj i := by
    by_cases h : i = 2
    · exact ⟨1, by subst h; exact IsConj.refl _⟩
    · refine ⟨0, ?_⟩
      have : auditSeq i = auditSeq (auditIdx (0 : Fin (1 + 1))) := by simp [auditSeq, auditIdx, h]
      rw [this]

theorem audit_condM : CondM (FreeGroup.lift fun j : Fin (1 + 1) => auditSeq (auditIdx j)) := by
  have h1 : (FreeGroup.lift fun j : Fin (1 + 1) => auditSeq (auditIdx j)) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    fin_cases j <;> simp [auditSeq, auditIdx]
  intro m
  rw [h1]
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab
  · intro a
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨QuotientGroup.mk a, rfl⟩

/-- The theorem applies and gives the order 1 with an odd coefficient. -/
theorem audit_order {m : ℤ} {c : Polynomial ℤ} (hV : IsExpansion auditWord.closure.jonesPolynomial m c) :
    Polynomial.X ∣ c ∧ Odd (c.coeff 1) ∧ ¬ Polynomial.X ^ 2 ∣ c := by
  have key : ∀ k, k = numComponents auditWord - 1 →
      LinkData auditWord (FreeGroup (Fin 2)) auditSeq k auditIdx →
      CondM (FreeGroup.lift fun j : Fin (k + 1) => auditSeq (auditIdx j)) →
      Polynomial.X ^ k ∣ c ∧ Odd (c.coeff k) ∧ ¬ Polynomial.X ^ 2 ∣ c := by
    rintro k rfl h hM
    have h1 := order_eq_of_condM _ h hM hV
    rw [audit_components] at h1 ⊢
    exact h1
  have h := key 1 (by rw [audit_components]) audit_linkData audit_condM
  rwa [pow_one] at h

end JonesFitting

#check @JonesFitting.audit_order
#print axioms JonesFitting.audit_linkData
#print axioms JonesFitting.audit_condM
#print axioms JonesFitting.audit_components
#print axioms JonesFitting.audit_order
