-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The bound on the number of Jones polynomials modulo p in a window of powers of t: proof.
-/
import OurWork.ResidueClasses.Proofs

/-!
# Jones polynomials modulo `p` in a window: proof

A polynomial `q` in the window, moved to start at `t ^ 0`, is determined by its remainder and its
quotient on division by `f`.  The remainder is determined by the residue class, and the quotient
has degree less than `w - 7`.
-/

open scoped Manifold
open Polynomial LaurentPolynomial

namespace OurWork

/-- The polynomial `f` modulo `p` as an ordinary polynomial. -/
noncomputable def FABF (p : ℕ) : (ZMod p)[X] :=
  (X - 1) * (X ^ 3 - 1) * ((X ^ 2 + 1) * (X ^ 2 - X + 1))

theorem toLaurent_FABF (p : ℕ) : toLaurent (FABF p) = fABF p := by
  simp only [FABF, fABF, map_mul, map_sub, map_add, map_pow, map_one, toLaurent_X]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem monic_FABF : (FABF p).Monic := by
  have h1 : (X - 1 : (ZMod p)[X]).Monic := by monicity!
  have h2 : (X ^ 3 - 1 : (ZMod p)[X]).Monic := by monicity!
  exact (h1.mul h2).mul ((monic_Q₄ p).mul (monic_Q₆ p))

theorem natDegree_FABF : (FABF p).natDegree = 8 := by
  have h1 : (X - 1 : (ZMod p)[X]).Monic := by monicity!
  have h2 : (X ^ 3 - 1 : (ZMod p)[X]).Monic := by monicity!
  have d1 : (X - 1 : (ZMod p)[X]).natDegree = 1 := by compute_degree!
  have d2 : (X ^ 3 - 1 : (ZMod p)[X]).natDegree = 3 := by compute_degree!
  change ((X - 1) * (X ^ 3 - 1) * (Q₄ p * Q₆ p)).natDegree = 8
  rw [(h1.mul h2).natDegree_mul ((monic_Q₄ p).mul (monic_Q₆ p)), h1.natDegree_mul h2,
    (monic_Q₄ p).natDegree_mul (monic_Q₆ p), d1, d2, natDegree_Q₄, natDegree_Q₆]

/-- Divisibility by `f` of ordinary polynomials can be tested among Laurent polynomials. -/
theorem FABF_dvd {q : (ZMod p)[X]} (h : fABF p ∣ toLaurent q) : FABF p ∣ q := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨n, g', hg'⟩ := exists_T_pow g
  have e : q * X ^ n = FABF p * g' := by
    apply toLaurent_injective
    rw [map_mul, map_mul, toLaurent_X_pow, hg', hg, toLaurent_FABF, mul_assoc]
  have hco : IsCoprime (FABF p) (X ^ n) := by
    refine IsCoprime.pow_right ⟨1, -(X ^ 7 - 2 * X ^ 6 + 3 * X ^ 5 - 4 * X ^ 4 + 4 * X ^ 3 -
      4 * X ^ 2 + 3 * X - 2), ?_⟩
    rw [FABF]
    ring
  exact hco.dvd_of_dvd_mul_right ⟨g', e⟩

/-- A Laurent polynomial in the window is `t ^ a` times a polynomial of degree at most `w`. -/
theorem exists_shift {a : ℤ} {w : ℕ} {g : (ZMod p)[T;T⁻¹]}
    (hg : ∀ j : ℤ, g.coeff j ≠ 0 → a ≤ j ∧ j ≤ a + w) :
    ∃ q : (ZMod p)[X], q.natDegree ≤ w ∧ toLaurent q = T (-a) * g := by
  obtain ⟨n, q, hq⟩ := exists_T_pow (T (-a) * g)
  have key : ∀ (f : (ZMod p)[T;T⁻¹]) (i n : ℤ), (f * T n).coeff i = f.coeff (i - n) := by
    intro f i n
    rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
  have hc : ∀ i : ℕ, q.coeff i = g.coeff ((i : ℤ) - n + a) := by
    intro i
    have h1 : (toLaurent q).coeff (i : ℤ) = q.coeff i := by
      rw [coeff_toLaurent]
      exact Finsupp.mapDomain_apply Nat.cast_injective _ _
    rw [← h1, hq, key, mul_comm, key, sub_neg_eq_add]
  have hX : X ^ n ∣ q := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [hc]
    by_contra hne
    have := (hg _ hne).1
    omega
  obtain ⟨r, rfl⟩ := hX
  refine ⟨r, ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have h := hc (i + n)
    rw [mul_comm, coeff_mul_X_pow] at h
    rw [h]
    by_contra hne
    have := (hg _ hne).2
    push_cast at this
    omega
  · rw [map_mul, toLaurent_X_pow] at hq
    exact (isUnit_T (R := ZMod p) n).mul_left_cancel (by rw [hq, mul_comm])

/-- The number of Jones polynomials in the window is at most the number of residue classes times
`p ^ (w - 7)`. -/
theorem card_jonesWindow_le_mul (hfin : (jonesClasses p).Finite) (a : ℤ) (w : ℕ) (hw : 7 ≤ w) :
    (jonesWindow p a w).Finite ∧
      Nat.card (jonesWindow p a w) ≤ Nat.card (jonesClasses p) * p ^ (w - 7) := by
  have hch : ∀ g : jonesWindow p a w, ∃ q : (ZMod p)[X], q.natDegree ≤ w ∧
      toLaurent q = T (-a) * (g : (ZMod p)[T;T⁻¹]) := fun g => exists_shift g.2.2
  choose q hqd hq using hch
  let Φ : jonesWindow p a w → jonesClasses p × (Fin (w - 7) → ZMod p) := fun g =>
    (⟨Ideal.Quotient.mk _ (g : (ZMod p)[T;T⁻¹]), by
      obtain ⟨L, v, hv, h⟩ := g.2.1
      exact ⟨L, v, hv, by rw [h]⟩⟩, fun i => (q g /ₘ FABF p).coeff i)
  have hΦ : Function.Injective Φ := by
    intro g h hgh
    have h1 : Ideal.Quotient.mk (Ideal.span {fABF p}) (g : (ZMod p)[T;T⁻¹]) =
        Ideal.Quotient.mk _ (h : (ZMod p)[T;T⁻¹]) := congrArg Subtype.val (congrArg Prod.fst hgh)
    have h2 : ∀ i : Fin (w - 7), (q g /ₘ FABF p).coeff i = (q h /ₘ FABF p).coeff i :=
      fun i => congrFun (congrArg Prod.snd hgh) i
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
    have h3 : FABF p ∣ q g - q h := by
      apply FABF_dvd
      rw [map_sub, hq, hq, ← mul_sub]
      exact h1.mul_left _
    have hmod : q g %ₘ FABF p = q h %ₘ FABF p := by
      rw [← sub_eq_zero, ← sub_modByMonic]
      exact (modByMonic_eq_zero_iff_dvd monic_FABF).mpr h3
    have hdeg : ∀ x : jonesWindow p a w, ∀ i, w - 7 ≤ i → (q x /ₘ FABF p).coeff i = 0 := by
      intro x i hi
      have hd : (q x /ₘ FABF p).natDegree ≤ w - 8 := by
        rw [natDegree_divByMonic _ monic_FABF, natDegree_FABF]
        exact Nat.sub_le_sub_right (hqd x) 8
      rcases Nat.lt_or_ge (w - 8) i with hi' | hi'
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · have h0 : (q x).degree < (FABF p).degree := by
          rw [degree_eq_natDegree monic_FABF.ne_zero, natDegree_FABF]
          exact lt_of_le_of_lt degree_le_natDegree (by
            have := hqd x
            exact_mod_cast (show (q x).natDegree < 8 by omega))
        rw [(divByMonic_eq_zero_iff monic_FABF).mpr h0, coeff_zero]
    have hdiv : q g /ₘ FABF p = q h /ₘ FABF p := by
      ext i
      rcases Nat.lt_or_ge i (w - 7) with hi | hi
      · exact h2 ⟨i, hi⟩
      · rw [hdeg g i hi, hdeg h i hi]
    have hqq : q g = q h := by
      rw [← modByMonic_add_div (q g) (FABF p), ← modByMonic_add_div (q h) (FABF p), hmod, hdiv]
    apply Subtype.ext
    refine (isUnit_T (R := ZMod p) (-a)).mul_left_cancel ?_
    rw [← hq, ← hq, hqq]
  have : Finite (jonesClasses p) := hfin
  have hF : Finite (jonesWindow p a w) := Finite.of_injective Φ hΦ
  refine ⟨Set.toFinite _, (Nat.card_le_card_of_injective Φ hΦ).trans (le_of_eq ?_)⟩
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Proof of `OurWork.card_jonesWindow_le`. -/
theorem card_jonesWindow_le_proved (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℤ) (w : ℕ)
    (hw : 7 ≤ w) : (jonesWindow p a w).Finite ∧
      Nat.card (jonesWindow p a w) ≤ 4 * Nat.card (subgroupNegOneThree p) * p ^ (w - 7) := by
  have hc := card_jonesClasses_proved p hp
  have hfin : (jonesClasses p).Finite := by
    refine Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero ?_)
    rw [hc]
    exact mul_ne_zero (by norm_num) Nat.card_pos.ne'
  rw [← hc]
  exact card_jonesWindow_le_mul hfin a w hw

/-- Proof of `OurWork.card_jonesWindow_three_le`. -/
theorem card_jonesWindow_three_le_proved (a : ℤ) (w : ℕ) (hw : 7 ≤ w) :
    (jonesWindow 3 a w).Finite ∧ Nat.card (jonesWindow 3 a w) ≤ 10 * 3 ^ (w - 7) := by
  have hc := card_jonesClasses_three_proved
  have hfin : (jonesClasses 3).Finite := by
    refine Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero ?_)
    rw [hc]
    norm_num
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← hc]
  exact card_jonesWindow_le_mul hfin a w hw

end OurWork
