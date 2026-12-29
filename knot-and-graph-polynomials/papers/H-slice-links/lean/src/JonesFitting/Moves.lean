import JonesFitting.LickorishMillett
import JonesFitting.Exists

/-!
# Three-moves on closed braids

Multiplying a braid by a conjugate of `σ_i ^ 3` is a `3`-move on its closure. It changes the Jones
polynomial by a unit and by a multiple of `Φ = x² - 3 x + 3`. The other factor is a combination of
the polynomials of two closed braids, whose number `d` is smaller by at most one. So no links other
than closed braids are needed.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory PowerSeries Module

namespace JonesFitting

/-! ### The numbers `f(d)` and `e(d, j)` -/

/-- `f(d) = min (d, ⌈d / 2⌉ + 2)`. -/
def ff (d : ℕ) : ℕ := min d ((d + 1) / 2 + 2)

/-- The lower bound for the exponent of `3` in `c_j`: it is `d` for `j = 0`, it is
`max (d - 2 j + 1, 1)` for `1 ≤ j < f(d)`, and `0` for the other `j`. -/
def ee (d j : ℕ) : ℕ := if j = 0 then d else if j < ff d then max (d + 1 - 2 * j) 1 else 0

theorem ee_anti (d : ℕ) {j j' : ℕ} (h : j ≤ j') : ee d j' ≤ ee d j := by
  unfold ee ff; split_ifs <;> omega

theorem ee_mono {d d' : ℕ} (h : d ≤ d') (j : ℕ) : ee d j ≤ ee d' j := by
  unfold ee ff; split_ifs <;> omega

theorem ee_monotone (d : ℕ) : Monotone fun j => Ideal.span {(3 : ℤ) ^ ee d j} := fun _ _ h =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (ee_anti d h))

/-- The power series whose coefficient of `x ^ j` is divisible by `3 ^ e(d, j)` for all `j`. -/
def Kd (d : ℕ) : Ideal ℤ⟦X⟧ := coeffIdeal _ (ee_monotone d)

theorem mem_Kd {d : ℕ} {f : ℤ⟦X⟧} : f ∈ Kd d ↔ ∀ j, (3 : ℤ) ^ ee d j ∣ coeff j f :=
  forall_congr' fun _ => Ideal.mem_span_singleton

theorem Kd_anti {d d' : ℕ} (h : d ≤ d') : Kd d' ≤ Kd d := fun _ hf =>
  mem_Kd.2 fun j => (pow_dvd_pow _ (ee_mono h j)).trans (mem_Kd.1 hf j)

/-- `Φ = x² - 3 x + 3 = t² - t + 1`. -/
noncomputable def PhiS : ℤ⟦X⟧ := X ^ 2 - PowerSeries.C 3 * X ^ 1 + PowerSeries.C 3

/-- Multiplication by `Φ` raises the conditions from `d` to `d + 1`. -/
theorem Phi_mul_mem {d : ℕ} {f : ℤ⟦X⟧} (hf : f ∈ Kd d) : PhiS * f ∈ Kd (d + 1) := by
  rw [mem_Kd] at hf ⊢
  intro j
  have h3 : ∀ i, ee (d + 1) j ≤ ee d i + 1 → (3 : ℤ) ^ ee (d + 1) j ∣ 3 * coeff i f := by
    intro i hi
    refine (pow_dvd_pow _ hi).trans ?_
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul_left _ (hf i)
  rw [PhiS, add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul']
  refine dvd_add (dvd_sub ?_ ?_) (h3 j ?_)
  · split_ifs with h
    · refine (pow_dvd_pow _ ?_).trans (hf (j - 2))
      unfold ee ff; split_ifs <;> omega
    · exact dvd_zero _
  · split_ifs with h
    · refine h3 _ ?_
      unfold ee ff; split_ifs <;> omega
    · simp
  · unfold ee ff; split_ifs <;> omega

/-! ### The cube of a crossing -/

section cube

variable {R : Type*} [CommRing R] (a : Rˣ) {n : ℕ}

/-- `Φ = x² - 3 x + 3` with `x = 1 + a⁻⁴`. -/
def phiOf : R := xOf a ^ 2 - 3 * xOf a + 3

theorem cube_scalar : 3 * (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) +
    3 * (a : R) * ((a⁻¹ : Rˣ) : R) ^ 2 * jonesDelta a +
    ((a⁻¹ : Rˣ) : R) ^ 3 * jonesDelta a ^ 2 = (a : R) ^ 2 * phiOf a * ((a⁻¹ : Rˣ) : R) := by
  have h1 := a.mul_inv
  have hx : xOf a = 1 + ((a⁻¹ : Rˣ) : R) ^ 4 := by simp [xOf]
  rw [phiOf, hx, jonesDelta_def a]
  set A := (a : R)
  set B := ((a⁻¹ : Rˣ) : R)
  linear_combination (A ^ 2 * B * (A * B - 2) + 3 * A * B ^ 4 - B ^ 7 * (A * B + 1)) * h1

theorem crossing_cube (i : Fin (n - 1)) :
    (jones n a (BraidGroup.sigma i ^ 3) : TemperleyLieb R (jonesDelta a) n) =
      (a : R) ^ 3 • 1 + ((a : R) ^ 2 * phiOf a) •
        ((jones n a (BraidGroup.sigma i) : TemperleyLieb R (jonesDelta a) n) - (a : R) • 1) := by
  rw [map_pow, Units.val_pow_eq_pow_val, jones_sigma, jonesUnit_val, crossing_def, pow_succ, pow_two]
  have he := e_mul_self (R := R) (δ := jonesDelta a) i
  simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, he, smul_smul, smul_add]
  linear_combination (norm := module) cube_scalar a • e (jonesDelta a) i

end cube

/-! ### The open trace of a braid in the ring `ℤ⟦x⟧` with a fourth root of `t` -/

variable {n : ℕ}

/-- The open trace of a braid. It is the Jones polynomial of the closure up to a unit. -/
noncomputable def OT (b : BraidGroup (n + 1)) : BigRing :=
  openTrace (aBig ^ 2) (spinRep (aBig ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq aBig)
    (jones (n + 1) aBig b : TemperleyLieb BigRing (jonesDelta aBig) (n + 1)))

/-- The ideal `Kd d` in the larger ring. -/
noncomputable def KB (d : ℕ) : Ideal BigRing := (Kd d).map (algebraMap ℤ⟦X⟧ BigRing)

theorem KB_anti {d d' : ℕ} (h : d ≤ d') : KB d' ≤ KB d := Ideal.map_mono (Kd_anti h)

theorem phi_mul_KB {d : ℕ} {z : BigRing} (hz : z ∈ KB d) : phiOf aBig * z ∈ KB (d + 1) := by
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
  exact Ideal.mul_mem_left _ _ (Phi_mul_mem hg)

/-- The change of the open trace under a `3`-move. -/
theorem OT_cube (g c : BraidGroup (n + 1)) (i : Fin (n + 1 - 1)) :
    OT (g * BraidGroup.sigma i ^ 3 * g⁻¹ * c) = (aBig : BigRing) ^ 3 * OT c +
      (aBig : BigRing) ^ 2 * (phiOf aBig *
        (OT (g * BraidGroup.sigma i * g⁻¹ * c) - (aBig : BigRing) * OT c)) := by
  have h : (jones (n + 1) aBig (g * BraidGroup.sigma i ^ 3 * g⁻¹ * c) :
      TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) =
      ((aBig : BigRing) ^ 3 - (aBig : BigRing) ^ 2 * phiOf aBig * aBig) •
        (jones (n + 1) aBig c : TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) +
      ((aBig : BigRing) ^ 2 * phiOf aBig) •
        (jones (n + 1) aBig (g * BraidGroup.sigma i * g⁻¹ * c) :
          TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) := by
    have hg : (jones (n + 1) aBig g : TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) *
        (jones (n + 1) aBig g⁻¹ : TemperleyLieb BigRing (jonesDelta aBig) (n + 1)) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    rw [map_mul, map_mul, map_mul, map_mul _ (_ * _) c, map_mul _ _ g⁻¹, map_mul _ g]
    simp only [Units.val_mul]
    rw [crossing_cube]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_one,
      hg, one_mul, smul_smul, sub_smul]
    abel
  rw [OT, h, map_add, map_smul, map_smul, openTrace_add, openTrace_smul, openTrace_smul, ← OT, ← OT]
  ring

/-! ### The number `d` of a braid -/

/-- The dimension of the space of vectors modulo `3` fixed by the Burau matrix, `d + 1`. -/
noncomputable def fx (b : BraidGroup (n + 1)) : ℕ :=
  finrank (ZMod 3) (LinearMap.ker (b3 b - 1).mulVecLin)

theorem mem_fix {b : BraidGroup (n + 1)} {y : Fin (n + 1) → ZMod 3} :
    y ∈ LinearMap.ker (b3 b - 1).mulVecLin ↔ b3 b *ᵥ y = y := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

theorem fx_mul_of_b3 {h : BraidGroup (n + 1)} (hh : b3 h = 1) (b : BraidGroup (n + 1)) :
    fx (h * b) = fx b := by
  rw [fx, fx, b3_mul, hh, one_mul]

theorem bz_conj_sigma (g : BraidGroup (n + 1)) (i : Fin (n + 1 - 1)) (y : Fin (n + 1) → ℤ) :
    bz (g * BraidGroup.sigma i * g⁻¹) *ᵥ y =
      y + om (bz g *ᵥ uv ℤ (n + 1) i) y • (bz g *ᵥ uv ℤ (n + 1) i) := by
  have h1 : bz g *ᵥ (bz g⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, bz_mul_inv, Matrix.one_mulVec]
  rw [bz_mul, bz_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, bz_sigma_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, h1]
  congr 2
  rw [← om_bz g, h1]

theorem bz_conj_cube (g : BraidGroup (n + 1)) (i : Fin (n + 1 - 1)) (y : Fin (n + 1) → ℤ) :
    bz (g * BraidGroup.sigma i ^ 3 * g⁻¹) *ᵥ y =
      y + (3 * om (bz g *ᵥ uv ℤ (n + 1) i) y) • (bz g *ᵥ uv ℤ (n + 1) i) := by
  have e : g * BraidGroup.sigma i ^ 3 * g⁻¹ = (g * BraidGroup.sigma i * g⁻¹) *
      ((g * BraidGroup.sigma i * g⁻¹) * (g * BraidGroup.sigma i * g⁻¹)) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left]
  have h := bz_conj_sigma g i
  rw [e]
  generalize g * BraidGroup.sigma i * g⁻¹ = s at h ⊢
  rw [bz_mul, bz_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, h, h]
  simp only [om_add_right, om_smul_right, om_self, mul_zero, add_zero]
  module

theorem b3_conj_cube (g : BraidGroup (n + 1)) (i : Fin (n + 1 - 1)) :
    b3 (g * BraidGroup.sigma i ^ 3 * g⁻¹) = 1 := by
  refine Matrix.mulVec_injective (funext fun y => ?_)
  obtain ⟨z, rfl⟩ := exists_lift y
  rw [Matrix.one_mulVec, b3, map_mulVec_cast, bz_conj_cube]
  ext j
  have h3 : (3 : ZMod 3) = 0 := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [h3]; ring

/-- Multiplying by one conjugate of a generator lowers the dimension by at most one. -/
theorem fx_conj_sigma (g b : BraidGroup (n + 1)) (i : Fin (n + 1 - 1)) :
    fx b ≤ fx (g * BraidGroup.sigma i * g⁻¹ * b) + 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let v : Fin (n + 1) → ZMod 3 := fun j => ((bz g *ᵥ uv ℤ (n + 1) i) j : ZMod 3)
  let K := LinearMap.ker (b3 b - 1).mulVecLin
  let φ : K →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun y => om v y
      map_add' := fun x y => om_add_right _ _ _
      map_smul' := fun r x => om_smul_right _ _ _ }
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : finrank (ZMod 3) (LinearMap.range φ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range φ)
  have hmap : ∀ y ∈ (LinearMap.ker φ).map K.subtype,
      y ∈ LinearMap.ker (b3 (g * BraidGroup.sigma i * g⁻¹ * b) - 1).mulVecLin := by
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : b3 b *ᵥ (y : Fin (n + 1) → ZMod 3) = y := mem_fix.1 y.2
    have hy2 : om v (y : Fin (n + 1) → ZMod 3) = 0 := hy
    rw [mem_fix, b3_mul, ← Matrix.mulVec_mulVec]
    change b3 (g * BraidGroup.sigma i * g⁻¹) *ᵥ (b3 b *ᵥ (y : Fin (n + 1) → ZMod 3)) = y
    rw [hy1]
    obtain ⟨z, hz⟩ := exists_lift (y : Fin (n + 1) → ZMod 3)
    rw [← hz] at hy2 ⊢
    rw [b3, map_mulVec_cast, bz_conj_sigma]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
    rw [om_cast, hy2, zero_mul, add_zero]
  have h3 := Submodule.finrank_mono hmap
  rw [Submodule.finrank_map_subtype_eq] at h3
  have h4 : fx b = finrank (ZMod 3) K := rfl
  have h5 : fx (g * BraidGroup.sigma i * g⁻¹ * b) = finrank (ZMod 3)
    (LinearMap.ker (b3 (g * BraidGroup.sigma i * g⁻¹ * b) - 1).mulVecLin) := rfl
  omega

/-! ### Invariance under three-moves -/

/-- The conjugates of the cubes of the generators. -/
def cubes (n : ℕ) : Set (BraidGroup (n + 1)) :=
  {h | ∃ (g : BraidGroup (n + 1)) (i : Fin (n + 1 - 1)), h = g * BraidGroup.sigma i ^ 3 * g⁻¹}

/-- The group generated by the conjugates of the cubes of the generators. -/
def moveGroup (n : ℕ) : Subgroup (BraidGroup (n + 1)) := Subgroup.closure (cubes n)

theorem b3_moveGroup {h : BraidGroup (n + 1)} (hh : h ∈ moveGroup n) : b3 h = 1 := by
  induction hh using Subgroup.closure_induction with
  | mem h hh => obtain ⟨g, i, rfl⟩ := hh; exact b3_conj_cube g i
  | one => exact b3_one
  | mul x y _ _ hx hy => rw [b3_mul, hx, hy, one_mul]
  | inv x _ hx =>
    have := b3_mul x x⁻¹
    rwa [mul_inv_cancel, b3_one, hx, one_mul, eq_comm] at this

/-- If the theorem holds for `d`, then membership in the ideal for `d + 1` does not change under
`3`-moves of braids whose number is at least `d + 1`. -/
theorem OT_moveGroup {d : ℕ} (ih : ∀ b : BraidGroup (n + 1), d + 1 ≤ fx b → OT b ∈ KB d)
    {h : BraidGroup (n + 1)} (hh : h ∈ moveGroup n) :
    ∀ b : BraidGroup (n + 1), d + 2 ≤ fx b → (OT (h * b) ∈ KB (d + 1) ↔ OT b ∈ KB (d + 1)) := by
  induction hh using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨g, i, rfl⟩ := hh
    intro b hb
    have h1 := ih (g * BraidGroup.sigma i * g⁻¹ * b) (by have := fx_conj_sigma g b i; omega)
    have h2 := ih b (by omega)
    have h3 := phi_mul_KB (Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ (aBig : BigRing) h2))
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

/-! ### From the open trace to the coefficients -/

/-- For every ideal `I` of `ℤ⟦x⟧`, the open trace lies in the extension of `I` exactly if the
polynomial `c` of an expansion of the Jones polynomial lies in `I`. -/
theorem OT_mem_iff (w : BraidWord (n + 1)) (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion w.closure.jonesPolynomial m c) (I : Ideal ℤ⟦X⟧) :
    OT w.toBraid ∈ I.map (algebraMap ℤ⟦X⟧ BigRing) ↔ (c : ℤ⟦X⟧) ∈ I := by
  have h1 := BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial aBig w
  rw [MarkovBraid.jonesTrace_def] at h1
  have h2 := neg_q_mul_markovTrace (aBig ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq aBig) n
    (jones (n + 1) aBig w.toBraid)
  set V := LaurentPolynomial.eval₂ (Int.castRingHom BigRing) (aBig⁻¹ ^ 2) w.closure.jonesPolynomial
    with hVdef
  set U := (-aBig ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ w.toBraid))
  have h4 : -((aBig ^ 2 : BigRingˣ) : BigRing) * V = (U : BigRing) * OT w.toBraid := by
    apply jonesDelta_regular
    change jonesDelta aBig * _ = jonesDelta aBig * _
    rw [mul_left_comm, ← h1, mul_left_comm, h2, mul_left_comm]; rfl
  have hc : LaurentPolynomial.eval₂ (Int.castRingHom BigRing) (aBig⁻¹ ^ 2)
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
  rw [hV, map_mul, LaurentPolynomial.eval₂_T, hc] at hVdef
  rw [← Ideal.unit_mul_mem_iff_mem _ U.isUnit, ← h4, neg_mul, neg_mem_iff,
    Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _), hVdef,
    Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _), ← Ideal.mem_comap,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

end JonesFitting
