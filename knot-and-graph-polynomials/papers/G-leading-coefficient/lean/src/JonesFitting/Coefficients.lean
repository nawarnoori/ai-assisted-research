import JonesFitting.Braid

/-!
# From the ideal to the coefficients

The ring used is `ℤ⟦x⟧` with a fourth root of `t = x - 1` adjoined. Laurent polynomials in
`t ^ (1/4)` map to it. An element of the target ideal that comes from `ℤ⟦x⟧` has its coefficient
of `x ^ j` in the ideal of the minors of size `n - 2 j`.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb PowerSeries

namespace JonesFitting

/-- For an increasing sequence of ideals `D j` of `ℤ`, the power series whose coefficient of
`x ^ j` lies in `D j` for every `j` form an ideal. This is Lemma 2.1 of the paper. -/
def coeffIdeal (D : ℕ → Ideal ℤ) (hD : Monotone D) : Ideal ℤ⟦X⟧ where
  carrier := {f | ∀ j, coeff j f ∈ D j}
  add_mem' hf hg j := by rw [map_add]; exact Ideal.add_mem _ (hf j) (hg j)
  zero_mem' j := by simp
  smul_mem' g f hf j := by
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (hD ?_ (hf p.2))
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    omega

variable {n : ℕ}

theorem monotone_minors (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Monotone fun j => minorIdeal A (n - 2 * j) :=
  fun _ _ h => minorIdeal_antitone A (by omega)

theorem target_le (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    target (X : ℤ⟦X⟧) n A ≤ coeffIdeal _ (monotone_minors A) := by
  refine iSup_le fun j => Ideal.mul_le.2 fun f hf g hg => ?_
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [mul_assoc]
  refine Ideal.mul_mem_left _ _ ?_
  have hg' : g ∈ (minorIdeal A (n - 2 * j)).map (Int.castRingHom ℤ⟦X⟧) := hg
  refine Submodule.span_induction (p := fun g _ => (X : ℤ⟦X⟧) ^ j * g ∈
    coeffIdeal _ (monotone_minors A)) ?_ ?_ ?_ ?_ hg'
  · rintro _ ⟨d, hd, rfl⟩ i
    have hd' : (Int.castRingHom ℤ⟦X⟧) d = PowerSeries.C d := by simp
    rw [hd', mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h
    · rw [mul_one, h]; exact hd
    · simp
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact Ideal.add_mem _ hx hy
  · intro r x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

/-- `t = x - 1` as a power series. -/
noncomputable def tS : ℤ⟦X⟧ := X - 1

theorem isUnit_tS : IsUnit tS := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp [tS]

/-- The polynomial whose root is a fourth root of `t`. -/
noncomputable def rootPoly : Polynomial ℤ⟦X⟧ := Polynomial.X ^ 4 - Polynomial.C tS

theorem rootPoly_monic : rootPoly.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)

/-- The ring `ℤ⟦x⟧` with a fourth root of `t` adjoined. -/
abbrev BigRing : Type := AdjoinRoot rootPoly

instance : Module.Free ℤ⟦X⟧ BigRing := rootPoly_monic.free_adjoinRoot

theorem natDegree_rootPoly : rootPoly.natDegree = 4 := by
  rw [rootPoly]; exact Polynomial.natDegree_X_pow_sub_C _

instance : Nontrivial BigRing :=
  AdjoinRoot.nontrivial _ (by
    rw [Polynomial.degree_eq_natDegree rootPoly_monic.ne_zero, natDegree_rootPoly]; norm_num)

theorem root_pow_four : (AdjoinRoot.root rootPoly) ^ 4 = algebraMap ℤ⟦X⟧ BigRing tS := by
  have h := AdjoinRoot.eval₂_root rootPoly
  rw [rootPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact sub_eq_zero.1 h

theorem isUnit_root : IsUnit (AdjoinRoot.root rootPoly) := by
  refine (isUnit_pow_iff (n := 4) (by norm_num)).1 ?_
  rw [root_pow_four]; exact isUnit_tS.map _

/-- The unit `a` with `a⁻⁴ = t`. -/
noncomputable def aBig : BigRingˣ := isUnit_root.unit⁻¹

theorem aBig_inv_pow_four : ((aBig⁻¹ ^ 4 : BigRingˣ) : BigRing) = algebraMap ℤ⟦X⟧ BigRing tS := by
  rw [aBig, inv_inv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, root_pow_four]

theorem xOf_aBig : xOf aBig = algebraMap ℤ⟦X⟧ BigRing X := by
  rw [xOf, aBig_inv_pow_four, tS, map_sub, map_one]; ring

theorem jonesDelta_regular : IsLeftRegular (jonesDelta aBig) := by
  have hd : jonesDelta aBig = -((aBig ^ 2 : BigRingˣ) : BigRing) * algebraMap ℤ⟦X⟧ BigRing X := by
    rw [← xOf_aBig, xOf, jonesDelta_def, neg_mul, mul_add, mul_one, ← Units.val_mul]
    have : aBig ^ 2 * aBig⁻¹ ^ 4 = aBig⁻¹ ^ 2 := by
      rw [show aBig⁻¹ ^ 4 = aBig⁻¹ ^ 2 * aBig⁻¹ ^ 2 by rw [← pow_add], ← mul_assoc, ← mul_pow,
        mul_inv_cancel, one_pow, one_mul]
    rw [this]; simp
  rw [hd]
  refine IsLeftRegular.mul (aBig ^ 2).isUnit.neg.isRegular.left ?_
  intro u v h
  have h' : (X : ℤ⟦X⟧) • u = (X : ℤ⟦X⟧) • v := by
    simpa [Algebra.smul_def] using h
  exact smul_right_injective BigRing (PowerSeries.X_ne_zero) h'

theorem target_map (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    target (xOf aBig) n A = (target (X : ℤ⟦X⟧) n A).map (algebraMap ℤ⟦X⟧ BigRing) := by
  rw [target, target, Ideal.map_iSup]
  congr 1; funext j
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow, xOf_aBig, Ideal.map_map]
  congr 2

/-- **The coefficients of the Jones polynomial lie in ideals of minors.** Write the Jones polynomial
of the closure of a braid word on `n + 1` strands as `T ^ m * c (T ^ 2 + 1)` with a polynomial `c`
over the integers; here `T ^ 2 = t`. Then the coefficient `c_j` lies in the ideal generated by the
minors of size `n - 2 j` of `1 - B`, with `B` the unreduced Burau matrix at `t = -1`. -/
theorem coeff_mem_minorIdeal (w : BraidWord (n + 1)) (m : ℤ) (c : Polynomial ℤ)
    (hV : w.closure.jonesPolynomial = LaurentPolynomial.T m *
      c.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2 + 1)) (j : ℕ) :
    c.coeff j ∈ minorIdeal (1 - burauInt w) (n - 2 * j) := by
  have h := eval_jones_mem_target aBig jonesDelta_regular w
  rw [target_map, hV, map_mul, LaurentPolynomial.eval₂_T] at h
  have h1 : LaurentPolynomial.eval₂ (Int.castRingHom BigRing) (aBig⁻¹ ^ 2)
      (c.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2 + 1)) =
      algebraMap ℤ⟦X⟧ BigRing (c : ℤ⟦X⟧) := by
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
  have h2 : algebraMap ℤ⟦X⟧ BigRing (c : ℤ⟦X⟧) ∈
      (target (X : ℤ⟦X⟧) n (1 - burauInt w)).map (algebraMap ℤ⟦X⟧ BigRing) :=
    (Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)).1 h
  have h3 : (c : ℤ⟦X⟧) ∈ target (X : ℤ⟦X⟧) n (1 - burauInt w) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := BigRing) (target (X : ℤ⟦X⟧) n _)]
    exact h2
  have h4 := target_le _ h3 j
  rwa [Polynomial.coeff_coe] at h4

end JonesFitting
