import JonesFitting.Even
import JonesFitting.Exists

/-!
# From `closedSeries` to the coefficients of the Jones polynomial

Both series agree up to a sign and a power of `t ^ (1/4)`. Their fourth powers agree up to a unit of
`ℤ⟦x⟧`. So the first non-zero coefficients agree up to sign.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries

namespace JonesFitting

variable {n : ℕ}

theorem φ_injective : Function.Injective φ := by
  intro u v h
  have h1 : u • (1 : BigRing) = v • (1 : BigRing) := by
    simpa [Algebra.smul_def] using h
  exact smul_left_injective ℤ⟦X⟧ one_ne_zero h1

theorem fourth_power {u : BigRingˣ} (hu : u ∈ Subgroup.closure {(-1 : BigRingˣ), aBig}) :
    ∃ g : ℤ⟦X⟧ˣ, (u : BigRing) ^ 4 = φ g := by
  have h : Subgroup.closure {(-1 : BigRingˣ), aBig} ≤
      (Units.map (φ : ℤ⟦X⟧ →* BigRing)).range.comap (powMonoidHom 4) := by
    rw [Subgroup.closure_le]
    rintro v (rfl | rfl)
    · refine ⟨1, ?_⟩
      ext1
      simp [Even.neg_pow (show Even 4 by decide)]
    · refine ⟨isUnit_tS.unit⁻¹, ?_⟩
      ext1
      exact φ_tInv
  obtain ⟨g, hg⟩ := h hu
  exact ⟨g, by simpa using (congrArg Units.val hg).symm⟩

/-- The fourth powers of the two series agree up to a unit. -/
theorem fourth_powers (w : BraidWord (n + 1)) (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion w.closure.jonesPolynomial m c) :
    ∃ g : ℤ⟦X⟧ˣ, (c : ℤ⟦X⟧) ^ 4 = g * closedSeries w ^ 4 := by
  obtain ⟨u, hu, h⟩ := eval_jones_eq w
  rw [hV, map_mul, LaurentPolynomial.eval₂_T] at h
  have h1 : LaurentPolynomial.eval₂ (Int.castRingHom BigRing) (aBig⁻¹ ^ 2)
      (c.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2 + 1)) = φ (c : ℤ⟦X⟧) := by
    have e : ((LaurentPolynomial.eval₂ (Int.castRingHom BigRing) (aBig⁻¹ ^ 2)).comp
        (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 2 + 1))) =
        (algebraMap ℤ⟦X⟧ BigRing).comp (Polynomial.coeToPowerSeries.ringHom) := by
      refine Polynomial.ringHom_ext (fun r => by simp) ?_
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_add,
        map_one, LaurentPolynomial.eval₂_T, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
      rw [← xOf_aBig, xOf, add_comm]
      congr 2
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul]
    exact RingHom.congr_fun e c
  rw [h1] at h
  have hA : aBig ∈ Subgroup.closure {(-1 : BigRingˣ), aBig} := Subgroup.subset_closure (by simp)
  set v : BigRingˣ := ((aBig⁻¹ ^ 2) ^ m)⁻¹ * u with hv
  have hvm : v ∈ Subgroup.closure {(-1 : BigRingˣ), aBig} :=
    mul_mem (inv_mem (Subgroup.zpow_mem _ (pow_mem (inv_mem hA) _) _)) hu
  have h2 : φ (c : ℤ⟦X⟧) = (v : BigRing) * φ (closedSeries w) := by
    rw [hv, Units.val_mul, mul_assoc, ← h, Units.inv_mul_cancel_left]
  obtain ⟨g, hg⟩ := fourth_power hvm
  refine ⟨g, φ_injective ?_⟩
  rw [map_pow, h2, mul_pow, hg, map_mul, map_pow]

/-- If the coefficients of `closedSeries w` below `j` vanish, then so do the numbers `c_i` with `i < j`,
and `c_j` is the coefficient of `closedSeries w` up to sign. -/
theorem coeff_compare (w : BraidWord (n + 1)) (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion w.closure.jonesPolynomial m c) (j : ℕ)
    (h0 : ∀ i < j, coeff i (closedSeries w) = 0) :
    (∀ i < j, c.coeff i = 0) ∧ (c.coeff j).natAbs = (coeff j (closedSeries w)).natAbs := by
  obtain ⟨g, hg⟩ := fourth_powers w m c hV
  obtain ⟨F, hF⟩ := PowerSeries.X_pow_dvd_iff.2 h0
  have hc : (X : ℤ⟦X⟧) ^ j ∣ (c : ℤ⟦X⟧) := by
    have h1 : (X : ℤ⟦X⟧) ^ (4 * j) ∣ (c : ℤ⟦X⟧) ^ 4 := by
      rw [hg, hF]; exact ⟨g * F ^ 4, by ring⟩
    rw [PowerSeries.X_pow_dvd_iff, ← nat_le_order_iff, order_pow] at h1
    rw [PowerSeries.X_pow_dvd_iff, ← nat_le_order_iff]
    cases hc : order (c : ℤ⟦X⟧) with
    | top => exact le_top
    | coe k =>
      rw [hc, nsmul_eq_mul] at h1
      have h2 : 4 * j ≤ 4 * k := by exact_mod_cast h1
      exact_mod_cast (show j ≤ k by omega)
  obtain ⟨c', hc'⟩ := hc
  have h2 : c' ^ 4 = g * F ^ 4 := by
    have h3 : ((X : ℤ⟦X⟧) ^ j) ^ 4 * c' ^ 4 = ((X : ℤ⟦X⟧) ^ j) ^ 4 * (g * F ^ 4) := by
      rw [← mul_pow, ← hc', hg, hF]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ PowerSeries.X_ne_zero)) h3
  have h4 : ∀ i, c.coeff i = coeff i ((X : ℤ⟦X⟧) ^ j * c') := fun i => by
    rw [← hc', Polynomial.coeff_coe]
  have h5 : coeff j ((X : ℤ⟦X⟧) ^ j * c') = constantCoeff c' := by
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  have h6 : coeff j ((X : ℤ⟦X⟧) ^ j * F) = constantCoeff F := by
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [h4]; exact PowerSeries.X_pow_dvd_iff.1 (Dvd.intro _ rfl) i hi
  · rw [h4, hF, h5, h6]
    have h7 := congrArg constantCoeff h2
    rw [map_pow, map_mul, map_pow] at h7
    have h8 : (constantCoeff (g : ℤ⟦X⟧)).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.1 (g.isUnit.map constantCoeff)
    have h9 := congrArg Int.natAbs h7
    rw [Int.natAbs_mul, h8, one_mul, Int.natAbs_pow, Int.natAbs_pow] at h9
    exact Nat.pow_left_injective (n := 4) (by norm_num) h9

end JonesFitting
