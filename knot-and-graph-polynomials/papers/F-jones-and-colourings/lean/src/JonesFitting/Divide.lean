import JonesFitting.Lift

/-!
# From the sixth root of unity to power series

If two state sums satisfy `F_w = (1 + t) ^ 4 F_{w'}` at `t = e^{iπ/3}`, then the difference is a multiple of
`Φ = t² - t + 1`, also in the ring of power series in `x = 1 + t`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ}

/-- `t` as a unit of the ring of Laurent polynomials. -/
noncomputable def tL : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

theorem FF_eval {S : Type*} [CommRing S] (u : Sˣ) (w : BraidWord (n + 1)) :
    LaurentPolynomial.eval₂ (Int.castRingHom S) u (FF tL w 1) = FF u w 1 := by
  rw [FF_map, Matrix.map_one _ (map_zero _) (map_one _)]
  congr 1
  ext
  change LaurentPolynomial.eval₂ (Int.castRingHom S) u (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.eval₂_T, _root_.zpow_one]

theorem poly_dvd (p : Polynomial ℤ) (z : ℂ) (hz : z ^ 2 - z + 1 = 0) (hp : Polynomial.aeval z p = 0) :
    (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ) ∣ p := by
  set q : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.X + 1 with hq
  have hdeg : q.natDegree = 2 := by rw [hq]; compute_degree!
  have hm : q.Monic := by rw [hq]; monicity!
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm]
  set r := p %ₘ q with hr
  have hrd : r.natDegree < 2 := by
    rw [← hdeg]; exact Polynomial.natDegree_modByMonic_lt p hm (by intro h; rw [h] at hdeg; simp at hdeg)
  have h1 : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  have h2 : Polynomial.aeval z r = 0 := by
    have h3 := congrArg (Polynomial.aeval z) (Polynomial.modByMonic_add_div p q)
    rw [map_add, map_mul, hp] at h3
    have h4 : Polynomial.aeval z q = 0 := by rw [hq]; simpa using hz
    rwa [h4, zero_mul, add_zero] at h3
  rw [h1] at h2
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_int_eq,
    eq_intCast, map_intCast] at h2
  -- the equation `α z + β = 0` with `z² - z + 1 = 0` gives `α² + α β + β² = 0`
  set α := r.coeff 1
  set β := r.coeff 0
  have h5 : ((α ^ 2 + α * β + β ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (α : ℂ) ^ 2 * hz + ((β : ℂ) + α - α * z) * h2
  have h6 : α ^ 2 + α * β + β ^ 2 = 0 := by exact_mod_cast h5
  have h7 : α = 0 := by nlinarith [sq_nonneg (α + 2 * β), sq_nonneg α]
  have h8 : β = 0 := by rw [h7] at h6; simpa using h6
  rw [h1, h7, h8]; simp

theorem laurent_dvd (P : LaurentPolynomial ℤ) (u : ℂˣ) (hz : (u : ℂ) ^ 2 - u + 1 = 0)
    (hP : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P = 0) :
    ∃ H : ℤ⟦X⟧, LaurentPolynomial.eval₂ (Int.castRingHom ℤ⟦X⟧) ts P = PhiS * H := by
  obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_pow P
  have key : ∀ {S : Type} [CommRing S] (v : Sˣ), LaurentPolynomial.eval₂ (Int.castRingHom S) v P *
      (v : S) ^ m = Polynomial.eval₂ (Int.castRingHom S) (v : S) p := by
    intro S _ v
    have h1 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom S) v) hp
    rw [map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent] at h1
    rw [h1, _root_.zpow_natCast]; push_cast; rfl
  have h1 := key u
  rw [hP, zero_mul] at h1
  obtain ⟨q, hq⟩ := poly_dvd p u hz h1.symm
  have h2 := key ts
  rw [hq, Polynomial.eval₂_mul] at h2
  have h3 : Polynomial.eval₂ (Int.castRingHom ℤ⟦X⟧) (ts : ℤ⟦X⟧)
      (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ) = PhiS := by
    have h3 : (PowerSeries.C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat _ 3
    rw [PhiS, h3]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, ts_val]
    ring
  rw [h3] at h2
  refine ⟨Polynomial.eval₂ (Int.castRingHom ℤ⟦X⟧) (ts : ℤ⟦X⟧) q * ((ts⁻¹ ^ m : ℤ⟦X⟧ˣ) : ℤ⟦X⟧), ?_⟩
  rw [← mul_assoc, ← h2, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  simp

/-- **The relation of the two power series.** -/
theorem Fw_frame {r : ℕ} (γ : Fin r → Conj n) (w : BraidWord (n + 1)) (k : Fin r → ℕ → ZMod 3)
    (hk : ∀ j, after w (k j) = k j) (hγ : HH γ k = 1) :
    ∃ H : ℤ⟦X⟧, Fw w = X ^ r * Fw (prodW γ ++ w) + PhiS * H := by
  let P : LaurentPolynomial ℤ := FF tL w 1 - (1 + LaurentPolynomial.T 1) ^ r * FF tL (prodW γ ++ w) 1
  have hz := aSix_root
  obtain ⟨H, hH⟩ := laurent_dvd P (aSix⁻¹ ^ 4) (by
      rw [Units.val_pow_eq_pow_val]; linear_combination hz) (by
    simp only [P, map_sub, map_mul, map_pow, map_add, map_one, FF_eval, LaurentPolynomial.eval₂_T]
    rw [zeta_prod γ w k hk hγ special_aSix]
    push_cast [_root_.zpow_one]; ring)
  refine ⟨H, ?_⟩
  simp only [P, map_sub, map_mul, map_pow, map_add, map_one, FF_eval, LaurentPolynomial.eval₂_T] at hH
  rw [← hH, Fw, Fw, _root_.zpow_one, ts_val]; ring

/-! ### The coefficients of a multiple of `Φ` -/

theorem PhiS_mul (f : ℤ⟦X⟧) : PhiS * f = X * (X * f) - PowerSeries.C 3 * (X * f) + PowerSeries.C 3 * f := by
  rw [PhiS]; ring

theorem coeff_Phi_zero (f : ℤ⟦X⟧) : coeff 0 (PhiS * f) = 3 * coeff 0 f := by
  rw [PhiS_mul, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, coeff_zero_X_mul]; ring

theorem coeff_Phi_one (f : ℤ⟦X⟧) : coeff 1 (PhiS * f) = 3 * coeff 1 f - 3 * coeff 0 f := by
  rw [PhiS_mul, map_add, map_sub, coeff_C_mul, coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul]; ring

theorem coeff_Phi_add_two (f : ℤ⟦X⟧) (k : ℕ) :
    coeff (k + 2) (PhiS * f) = 3 * coeff (k + 2) f - 3 * coeff (k + 1) f + coeff k f := by
  rw [PhiS_mul, map_add, map_sub, coeff_C_mul, coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]; ring

/-! ### The ideals that contain the residue -/

/-- The power series in `Kd 4` with `u f₂ + 3 v f₄` divisible by `9`. -/
def JI (u v : ℤ) : Ideal ℤ⟦X⟧ where
  carrier := {f | f ∈ Kd 4 ∧ (9 : ℤ) ∣ u * coeff 2 f + 3 * v * coeff 4 f}
  zero_mem' := ⟨Ideal.zero_mem _, by simp⟩
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨Ideal.add_mem _ h1 h3, ?_⟩
    rw [map_add, map_add]
    have := dvd_add h2 h4
    convert this using 1; ring
  smul_mem' := by
    rintro g f ⟨h1, h2⟩
    refine ⟨Ideal.mul_mem_left _ g h1, ?_⟩
    have h := mem_Kd.1 h1
    obtain ⟨f0, e0⟩ := h 0
    obtain ⟨f1, e1⟩ := h 1
    obtain ⟨f2, e2⟩ := h 2
    obtain ⟨f3, e3⟩ := h 3
    norm_num [ee, ff] at e0 e1 e2 e3
    rw [← coeff_zero_eq_constantCoeff_apply] at e0
    obtain ⟨z, hz⟩ := h2
    rw [smul_eq_mul, coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      show 4 - 3 = 1 from rfl]
    refine ⟨coeff 0 g * z + u * (coeff 1 g * (3 * f1) + coeff 2 g * (9 * f0)) +
      v * (coeff 1 g * f3 + coeff 2 g * f2 + coeff 3 g * (9 * f1) + coeff 4 g * (27 * f0)), ?_⟩
    linear_combination coeff 0 g * hz + u * coeff 1 g * e1 + u * coeff 2 g * e0 +
      3 * v * coeff 1 g * e3 + 3 * v * coeff 2 g * e2 + 3 * v * coeff 3 g * e1 + 3 * v * coeff 4 g * e0

theorem mem_JI {u v : ℤ} {f : ℤ⟦X⟧} :
    f ∈ JI u v ↔ f ∈ Kd 4 ∧ (9 : ℤ) ∣ u * coeff 2 f + 3 * v * coeff 4 f := Iff.rfl

theorem Phi_mul_JI (u v : ℤ) {f : ℤ⟦X⟧} (hf : f ∈ Kd 3) : PhiS * f ∈ JI u v := by
  refine ⟨Phi_mul_mem hf, ?_⟩
  have h := mem_Kd.1 hf
  obtain ⟨f0, e0⟩ := h 0
  obtain ⟨f1, e1⟩ := h 1
  obtain ⟨f2, e2⟩ := h 2
  norm_num [ee, ff] at e0 e1 e2
  rw [← coeff_zero_eq_constantCoeff_apply] at e0
  rw [show (2 : ℕ) = 0 + 2 from rfl, coeff_Phi_add_two, show (4 : ℕ) = 2 + 2 from rfl, coeff_Phi_add_two]
  refine ⟨u * (f2 - 3 * f1 + 3 * f0) + v * (coeff 4 f - coeff 3 f + f2), ?_⟩
  simp only [zero_add, show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl]
  linear_combination 3 * u * e2 - 3 * u * e1 + u * e0 + 3 * v * e2

theorem phi_mul_J (J : Ideal ℤ⟦X⟧) {d : ℕ} (hJ : ∀ f ∈ Kd d, PhiS * f ∈ J) {z : BigRing}
    (hz : z ∈ KB d) : phiOf aBig * z ∈ J.map (algebraMap ℤ⟦X⟧ BigRing) := by
  have hp : phiOf aBig = algebraMap ℤ⟦X⟧ BigRing PhiS := by
    have h3 : (PowerSeries.C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat _ 3
    rw [phiOf, xOf_aBig, PhiS, h3]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, pow_one]
  have h1 := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (phiOf aBig)) hz
  rw [KB, hp, ← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_mul] at h1
  rw [hp]
  refine Ideal.map_mono ?_ h1
  refine Ideal.mul_le.2 fun f hf g hg => ?_
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [mul_assoc]
  exact Ideal.mul_mem_left _ _ (hJ g hg)

/-- Membership of the open trace in an ideal that contains `Φ Kd d` does not change under `3`-moves. -/
theorem OT_move_J (J : Ideal ℤ⟦X⟧) {d : ℕ} (hJ : ∀ f ∈ Kd d, PhiS * f ∈ J)
    {h : BraidGroup (n + 1)} (hh : h ∈ moveGroup n) : ∀ b : BraidGroup (n + 1), d + 2 ≤ fx b →
      (OT (h * b) ∈ J.map (algebraMap ℤ⟦X⟧ BigRing) ↔ OT b ∈ J.map (algebraMap ℤ⟦X⟧ BigRing)) := by
  induction hh using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨g, i, rfl⟩ := hh
    intro b hb
    have h1 := OT_mem_KB d (g * BraidGroup.sigma i * g⁻¹ * b) (by have := fx_conj_sigma g b i; omega)
    have h2 := OT_mem_KB d b (by omega)
    have h3 := phi_mul_J J hJ (Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ (aBig : BigRing) h2))
    rw [OT_cube, Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ h3)]
    exact Ideal.unit_mul_mem_iff_mem _ (aBig.isUnit.pow 3)
  | one => intro b _; rw [one_mul]
  | mul x y hx hy ihx ihy =>
    intro b hb
    rw [mul_assoc, ihx _ (by rw [fx_mul_of_b3 (b3_moveGroup hy)]; exact hb), ihy b hb]
  | inv x hx ihx =>
    intro b hb
    have := ihx (x⁻¹ * b)
      (by rw [fx_mul_of_b3 (b3_moveGroup ((moveGroup n).inv_mem hx))]; exact hb)
    rw [mul_inv_cancel_left] at this
    exact this.symm

end JonesFitting
