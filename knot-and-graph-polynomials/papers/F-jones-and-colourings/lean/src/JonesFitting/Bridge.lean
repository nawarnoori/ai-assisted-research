import JonesFitting.Transitive

/-!
# The power series of a word and its lowest coefficients

`Fw w` is the open trace of a word up to a unit, as a power series in `x = 1 + t`.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory PowerSeries Module

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ}

/-- The power series of a word. -/
noncomputable def Fw (w : BraidWord (n + 1)) : ℤ⟦X⟧ := FF ts w 1

theorem openTrace_eq {R : Type*} [CommRing R] (a : Rˣ) (w : BraidWord (n + 1)) :
    openTrace (a ^ 2) (spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
      (jones (n + 1) a w.toBraid : TemperleyLieb R (jonesDelta a) (n + 1))) =
      (-((a ^ 2 : Rˣ) : R)) ^ (n + 1) * ((uw a w : Rˣ) : R) * FF (a⁻¹ ^ 4) w 1 := by
  have h := openTrace_word a w 1
  rwa [conj_one, lam_one, one_mul] at h

theorem OT_eq (w : BraidWord (n + 1)) : ∃ U : BigRingˣ,
    OT w.toBraid = (U : BigRing) * algebraMap ℤ⟦X⟧ BigRing (Fw w) := by
  have ht : Units.map ((algebraMap ℤ⟦X⟧ BigRing : ℤ⟦X⟧ →+* BigRing) : ℤ⟦X⟧ →* BigRing) ts = aBig⁻¹ ^ 4 := by
    ext; rw [aBig_inv_pow_four]; rfl
  refine ⟨(-(aBig ^ 2)) ^ (n + 1) * uw aBig w, ?_⟩
  rw [OT, openTrace_eq, Fw, FF_map, ht, Matrix.map_one _ (map_zero _) (map_one _)]
  push_cast; ring

/-- Membership of the open trace in an ideal that comes from the power series. -/
theorem OT_mem_Fw (w : BraidWord (n + 1)) (I : Ideal ℤ⟦X⟧) :
    OT w.toBraid ∈ I.map (algebraMap ℤ⟦X⟧ BigRing) ↔ Fw w ∈ I := by
  obtain ⟨U, hU⟩ := OT_eq w
  rw [hU, Ideal.unit_mul_mem_iff_mem _ U.isUnit, ← Ideal.mem_comap,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

theorem Fw_mem_Kd (w : BraidWord (n + 1)) {d : ℕ} (hd : d + 1 ≤ fx w.toBraid) (j : ℕ) :
    (3 : ℤ) ^ ee d j ∣ coeff j (Fw w) :=
  mem_Kd.1 ((OT_mem_Fw w _).1 (OT_mem_KB d w.toBraid hd)) j

/-! ### Ideals of minors -/

theorem minorIdeal_le_fitting (w : BraidWord (n + 1)) {q k : ℕ} (hk : n + 1 - k = q) :
    minorIdeal (1 - burauInt w) q ≤ fittingIdeal ℤ (colouringModule w) k := by
  intro z hz
  rw [fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _), Submodule.ker_mkQ,
    Module.finrank_fin_fun, hk]
  exact minorIdeal_le_minorsIdeal _ _ hz

theorem minorIdeal_le_three (w : BraidWord (n + 1)) (h : 3 ≤ fx w.toBraid) :
    minorIdeal (1 - burauInt w) (n - 1) ≤ Ideal.span {(3 : ℤ)} := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine (minorIdeal_le_fitting w (k := 2) (by omega)).trans
    ((fittingIdeal_le_span_pow (H := colouringModule w) 3 2).trans ?_)
  refine Ideal.span_singleton_le_span_singleton.2 ?_
  rw [finrank_colouring]
  exact dvd_pow_self _ (by omega)

theorem minorIdeal_le_nine (w : BraidWord (n + 1)) (hb : Raised w.toBraid) (h : 5 ≤ fx w.toBraid) :
    minorIdeal (1 - burauInt w) (n - 3) ≤ Ideal.span {(9 : ℤ)} := by
  obtain ⟨D, hD, φ, hφ⟩ := exists_surjective w hb 4 h
  refine (minorIdeal_le_fitting w (k := 4) (by omega)).trans
    ((fittingIdeal_le_of_surjective hφ _).trans ?_)
  rw [fittingIdeal_pi_cyclic (fun _ : Fin (D + 1) => (9 : ℤ))]
  refine Ideal.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Ideal.mem_span_singleton.2 (dvd_pow_self _ (by omega))

/-! ### The coefficients -/

theorem coeff_Fw (𝔪 : Ideal ℤ) (w : BraidWord (n + 1)) (K : ℕ)
    (hm : minorIdeal (1 - burauInt w) (n - (2 * K - 1)) ≤ 𝔪) :
    coeff K (Fw w) - Gs K w (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) ∈ 𝔪 := by
  have h1 : Near (X : ℤ⟦X⟧) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 1 := by
    refine ⟨Empty, inferInstance, 0, Empty.elim, Empty.elim, by simp, ?_⟩
    simp [toR]
  have h2 := (coeff_FF 𝔪 _ K hm w 0 1 1 h1 (one_mul _) (Nat.zero_le _)).2
  rwa [Matrix.map_one _ (map_zero _) (map_one _)] at h2

theorem coeff_zero_Fw (w : BraidWord (n + 1)) :
    coeff 0 (Fw w) = Gs 0 w (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := by
  rw [Fw, coeff_zero_eq_constantCoeff_apply, FF_map, ← FF_neg_one,
    Matrix.map_one _ (map_zero _) (map_one _)]
  congr 1
  ext; simp [ts_val]

theorem MM_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (MM Z).map φ = MM (Z.map φ) := by
  have h : (D₀ R n).map φ = D₀ S n := by
    ext i j
    rw [map_apply, D₀, D₀, diagonal_apply, diagonal_apply]
    split_ifs <;> simp
  rw [MM, MM, Matrix.map_sub φ (map_sub φ), Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.map_mul, h]

theorem Gs_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : BraidWord (n + 1)) :
    ∀ (K : ℕ) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R), φ (Gs K w Y) = Gs K w (Y.map φ) := by
  have hB : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, (toR R A).map φ = toR S A := by
    intro A; ext i j; simp [toR]
  have h0 : ∀ (w : BraidWord (n + 1)) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      φ (Gs 0 w Y) = Gs 0 w (Y.map φ) := by
    intro w Y
    rw [Gs, Gs, RingHom.map_det]
    congr 1
    exact (MM_map φ _).trans (by rw [Matrix.map_mul, hB])
  induction w with
  | nil => intro K Y; cases K with
    | zero => exact h0 _ _
    | succ K => simp [Gs]
  | cons l w ih =>
    intro K Y
    cases K with
    | zero => exact h0 _ _
    | succ K =>
      rw [Gs, Gs, map_add, map_mul, ih, ih, Matrix.map_mul, Matrix.map_mul, hB, ZZ_map]
      simp [sgn]

theorem Gs_cast (R : Type*) [CommRing R] (K : ℕ) (w : BraidWord (n + 1)) :
    ((Gs K w (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : ℤ) : R) = Gs K w 1 := by
  have := Gs_map (Int.castRingHom R) w K 1
  rwa [Matrix.map_one _ (map_zero _) (map_one _)] at this

end JonesFitting
