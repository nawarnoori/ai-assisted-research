import JonesFitting.Meridians
import JonesFitting.TwoGroup
import JonesFitting.Pole

/-!
# Statements and axioms of the theorems on links with vanishing Milnor invariants
-/

open TauCeti TauCeti.KnotTheory

namespace JonesFitting

-- Value.lean
#check @numComponents_pos
#print axioms numComponents_pos
#check @jones_eval_one
#print axioms jones_eval_one
#check @jones_eval_neg_one
#print axioms jones_eval_neg_one
#check @odd_eval_neg_one
#print axioms odd_eval_neg_one
#check @odd_coeff_of_X_pow_dvd
#print axioms odd_coeff_of_X_pow_dvd
#check @not_X_pow_dvd
#print axioms not_X_pow_dvd
#check @jones_trivial_link
#print axioms jones_trivial_link
#check @exists_quotient
#print axioms exists_quotient

-- Supersphere.lean
#check @Super.refl_refl
#print axioms Super.refl_refl
#check @Super.refl_self
#print axioms Super.refl_self
#check @Super.form_refl
#print axioms Super.form_refl
#check @Super.refl_conj
#print axioms Super.refl_conj
#check @Super.refl_injective
#print axioms Super.refl_injective
#check @Super.second_point
#print axioms Super.second_point
#check @Super.pos_identities
#print axioms Super.pos_identities
#check @Super.neg_identities
#print axioms Super.neg_identities
#check @Super.form_shear
#print axioms Super.form_shear

-- Colouring.lean
#check @Super.pp_act
#print axioms Super.pp_act
#check @Super.pp_injective
#print axioms Super.pp_injective
#check @Super.pp_surjective
#print axioms Super.pp_surjective
#check @Colouring.exists_fixedFamily
#print axioms Colouring.exists_fixedFamily
#check @X_pow_dvd_of_colouring
#print axioms X_pow_dvd_of_colouring
#check @order_eq_of_colouring
#print axioms order_eq_of_colouring
#check @quotient_of_colouring
#print axioms quotient_of_colouring

-- TwoGroup.lean
#check @pow_eq_one_of_filtration
#print axioms pow_eq_one_of_filtration
#check @isPGroup_of_filtration
#print axioms isPGroup_of_filtration

-- Pole.lean
#check @pow_eq_zero_of_many
#print axioms pow_eq_zero_of_many
#check @pow_mul_exp_mem
#print axioms pow_mul_exp_mem

-- Count.lean
#check @CountData.dvd_one
#print axioms CountData.dvd_one

-- Point.lean
#check @point_count
#print axioms point_count

-- Regular.lean
#check @Fermions.regular
#print axioms Fermions.regular

-- Word.lean
#check @Fermions.normalises
#print axioms Fermions.normalises
#check @psi_surjective
#print axioms psi_surjective

-- Operators.lean
#check @crossing_eq
#print axioms crossing_eq
#check @openTrace_eq
#print axioms openTrace_eq

-- Slice.lean
#check @eval_jones_eq
#print axioms eval_jones_eq
#check @otr_dvd
#print axioms otr_dvd
#check @X_pow_dvd_of_fixedFamily
#print axioms X_pow_dvd_of_fixedFamily
#check @order_eq_of_fixedFamily
#print axioms order_eq_of_fixedFamily
#check @quotient_of_fixedFamily
#print axioms quotient_of_fixedFamily

-- Existence.lean
#check @Super.point_of_refl
#print axioms Super.point_of_refl
#check @Super.refl_isPt
#print axioms Super.refl_isPt
#check @Super.lcs_le_cong
#print axioms Super.lcs_le_cong
#check @exists_colouring
#print axioms exists_colouring

-- Meridians.lean
#check @LinkData.exists_colouring
#print axioms LinkData.exists_colouring
#check @order_eq_of_condM
#print axioms order_eq_of_condM
#check @quotient_of_condM
#print axioms quotient_of_condM
#check @strandGen_closed
#print axioms strandGen_closed
#check @linkData_nil
#print axioms linkData_nil

/-- The hypotheses of the main theorem hold for the braid without crossings, and the theorem then gives the
order `n` for the trivial link with `n + 1` components. -/
example (n : ℕ) {m : ℤ} {c : Polynomial ℤ}
    (hV : IsExpansion (BraidWord.closure ([] : BraidWord (n + 1))).jonesPolynomial m c) :
    Polynomial.X ^ n ∣ c ∧ Odd (c.coeff n) := by
  have key : ∀ k, k = numComponents ([] : BraidWord (n + 1)) - 1 →
      LinkData ([] : BraidWord (n + 1)) (FreeGroup (Fin (n + 1))) (freeSeq n) k (fun j => (j : ℕ)) →
      CondM (FreeGroup.lift fun j : Fin (k + 1) => freeSeq n (j : ℕ)) →
      Polynomial.X ^ k ∣ c ∧ Odd (c.coeff k) := by
    rintro k rfl h hM
    have h1 := order_eq_of_condM _ h hM hV
    exact ⟨h1.1, h1.2.1⟩
  exact key n (by rw [numComponents_nil]; rfl) (linkData_nil n).1 (linkData_nil n).2

end JonesFitting
