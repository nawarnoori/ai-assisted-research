-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The divisibility theorem for knots whose Jones polynomial is 1 modulo m: proofs.
-/
import OurWork.Divisibility.Statements
import OurWork.Divisibility.Core
import Canon.LinkPoly.JonesValues.Proofs
import Canon.Knot.Arf.Proofs
import Canon.LinkPoly.Jones.Sanity
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Complex.CubeRootSquare

/-!
# Knots whose Jones polynomial is `1` modulo `m`: proofs

Route: the Jones polynomial of a knot is `subst2 w` for a Laurent polynomial `w` in `t`
(`LinkPoly.JonesSanity.exists_eval₂_eq_jones`).  The library's results give `w(1) = 1` and
`w(ω) = 1` at a primitive cube root of unity (`LinkPoly.eval_jones_one_and_cubeRoot_proved`),
`w'(1) = 0` (`LinkPoly.deriv_jones_one_proved`) and `w(i) ∈ {1, -1, 0}`
(`LinkPoly.eval_jones_I_proved`).  The algebra of `OurWork.core_factor` and
`OurWork.mod_factor` then gives the factorisations, and `subst2` carries them back to `V`.
-/

open scoped Manifold
open LaurentPolynomial

namespace OurWork

/-- What the library says about the Jones polynomial of a knot, in terms of the Laurent
polynomial `w` in `t` with `V = subst2 w`. -/
theorem knot_values
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    ∃ w : ℤ[T;T⁻¹], subst2 w = LinkPoly.jones P o ∧
      eval₂ (Int.castRingHom ℂ) 1 w = 1 ∧ moment w = 0 ∧
      (∃ ω : ℂˣ, IsCubeRoot ω ∧ eval₂ (Int.castRingHom ℂ) ω w = 1) ∧
      (eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) w = 1 ∨
        eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) w = -1 ∨
        eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) w = 0) := by
  obtain ⟨L, hKL, hPL⟩ := hP
  have hk : P.numComponentsB = 1 := by
    obtain ⟨D, hpres, -⟩ := hPL
    exact hpres.numComponents_eq
  obtain ⟨w, hw⟩ := LinkPoly.JonesSanity.exists_eval₂_eq_jones P.isPlanar hk o
  have hw' : subst2 w = LinkPoly.jones P o := hw
  refine ⟨w, hw', ?_, ?_, ?_, ?_⟩
  · -- the value at `1`
    have h := (LinkPoly.eval_jones_one_and_cubeRoot_proved (le_refl 1) L P o hPL).1
    rw [← hw', eval₂_subst2, one_pow] at h
    simpa using h
  · -- the derivative at `1`
    have h := (LinkPoly.deriv_jones_one_proved (le_refl 1) L P o hPL).2 rfl
    set V := LinkPoly.jones P o
    have hderiv : HasDerivAt (fun t : ℝ => ∑ k ∈ V.coeff.support, (V.coeff k : ℝ) *
        t ^ ((k : ℝ) / 2)) (∑ k ∈ V.coeff.support, (V.coeff k : ℝ) *
          (((k : ℝ) / 2) * (1 : ℝ) ^ ((k : ℝ) / 2 - 1))) 1 := by
      apply HasDerivAt.fun_sum
      intro k _
      exact (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul _
    rw [hderiv.deriv] at h
    simp only [Real.one_rpow, mul_one] at h
    have hmV : (moment V : ℝ) = 0 := by
      have : (moment V : ℝ) = 2 * ∑ k ∈ V.coeff.support, (V.coeff k : ℝ) * ((k : ℝ) / 2) := by
        rw [moment, Finsupp.sum, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [this, h, mul_zero]
    have hmV' : moment V = 0 := by exact_mod_cast hmV
    rw [← hw', moment_subst2] at hmV'
    omega
  · -- the value at a primitive cube root of unity
    have h := (LinkPoly.eval_jones_one_and_cubeRoot_proved (le_refl 1) L P o hPL).2
    set u := Units.mk0 (Complex.exp (4 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)
    refine ⟨u ^ 2, ⟨?_, ?_⟩, ?_⟩
    · have he := Complex.exp_four_pi_I_div_three_sq_add
      simp only [Units.val_pow_eq_pow_val, u, Units.val_mk0]
      linear_combination
        ((Complex.exp (4 * Real.pi * Complex.I / 3)) ^ 2 -
          Complex.exp (4 * Real.pi * Complex.I / 3) + 1) * he
    · intro him
      have he := Complex.exp_four_pi_I_div_three_sq_add
      set e := Complex.exp (4 * Real.pi * Complex.I / 3)
      have hz : (e ^ 2) ^ 2 + e ^ 2 + 1 = 0 := by
        linear_combination (e ^ 2 - e + 1) * he
      have hval : ((u ^ 2 : ℂˣ) : ℂ) = e ^ 2 := by simp [u, e]
      rw [hval] at him
      set z := e ^ 2
      have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [hzr] at hz
      have hz' : (z.re ^ 2 + z.re + 1 : ℝ) = 0 := by exact_mod_cast hz
      nlinarith [sq_nonneg (z.re + 1 / 2)]
    · rw [← hw', eval₂_subst2] at h
      exact h
  · -- the value at `i`, from the Arf invariant: `exp (π i / 4) ^ 2 = i`
    have hI := LinkPoly.eval_jones_I_proved (le_refl 1) K P o ⟨L, hKL, hPL⟩
    have hsq : (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _)) ^ 2 =
        Units.mk0 Complex.I Complex.I_ne_zero := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
      rw [← Complex.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi / 2 * Complex.I := by
        push_cast
        ring
      rw [h2, Complex.exp_pi_div_two_mul_I]
    rw [← hw', eval₂_subst2, hsq] at hI
    by_cases hex : ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (e : ZMod 2),
        K.IsotopicB L'.toSphere ∧ Knot.IsArfInvariant L' e
    · obtain ⟨L', e, hiso, harf⟩ := hex
      rw [hI.1 L' e hiso harf, Nat.sub_self, pow_zero, one_mul]
      rcases neg_one_pow_eq_or ℂ e.val with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hI.2 hex))

/-- `subst2` sends `T n` to `T (2 n)`. -/
theorem subst2_T (n : ℤ) : subst2 (T n) = T (2 * n) := by
  have h := subst2_C_mul_T 1 n
  simpa using h

/-- Every value of `subst2` has no odd powers of `T`. -/
theorem coeff_subst2_odd (w : ℤ[T;T⁻¹]) (k : ℤ) (hk : Odd k) : (subst2 w).coeff k = 0 := by
  rw [coeff_subst2, if_neg (Int.not_even_iff_odd.mpr hk)]

/-- Proof of `OurWork.jones_sub_one_factor_of_knot`. -/
theorem jones_sub_one_factor_of_knot_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    ∃ W : ℤ[T;T⁻¹], (∀ k : ℤ, Odd k → W.coeff k = 0) ∧
      LinkPoly.jones P o = 1 + (1 - T 2) * (1 - T 6) * W := by
  obtain ⟨w, hw, h1, hd, ⟨ω, hω, h3⟩, -⟩ := knot_values K P o hP
  obtain ⟨W, hW⟩ := core_factor w h1 hd ω hω h3
  refine ⟨subst2 W, coeff_subst2_odd W, ?_⟩
  rw [← hw, hW, map_add, map_mul, map_mul, map_sub, map_sub, map_pow, map_one, subst2_T]
  rw [mul_one, T_pow]
  norm_num

/-- Proof of `OurWork.jones_sub_one_factor_of_modEq` (Theorem 6.1 of our draft). -/
theorem jones_sub_one_factor_of_modEq_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (hV : ∀ k : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - 1).coeff k) :
    ∃ U : ℤ[T;T⁻¹], (∀ k : ℤ, Odd k → U.coeff k = 0) ∧
      LinkPoly.jones P o = 1 + (m : ℤ[T;T⁻¹]) * ((1 - T 2) * (1 - T 6) * (1 + T 4)) * U := by
  obtain ⟨w, hw, h1, hd, ⟨ω, hω, h3⟩, hI⟩ := knot_values K P o hP
  have hmod : ∀ k : ℤ, (m : ℤ) ∣ (w - 1).coeff k := by
    intro k
    have h := hV (2 * k)
    rw [← hw, ← map_one subst2, ← map_sub, coeff_subst2, if_pos (even_two_mul k)] at h
    have hk : 2 * k / 2 = k := by omega
    rwa [hk] at h
  obtain ⟨U, hU⟩ := mod_factor w h1 hd ω hω h3 m hm hmod hI
  refine ⟨subst2 U, coeff_subst2_odd U, ?_⟩
  rw [← hw, hU, map_add, map_mul, map_mul, map_mul, map_mul, map_sub, map_sub, map_add, map_pow,
    map_pow, map_one, map_natCast, subst2_T]
  rw [mul_one, T_pow, T_pow]
  norm_num

end OurWork
