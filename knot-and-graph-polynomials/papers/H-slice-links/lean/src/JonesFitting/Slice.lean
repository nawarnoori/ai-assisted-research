import JonesFitting.Operators
import JonesFitting.Point
import JonesFitting.Value
import JonesFitting.Coefficients

/-!
# The Jones polynomial of a closed braid with a fixed family

`FixedFamily K w r z` says that `z` is a family of odd elements of the Grassmann algebra over `K` with `r`
generators that is fixed by the braid word `w`, vanishes at the first strand, and generates the
Grassmann algebra. The main theorem: if there is such a family with `r = 2 (μ - 1)`, where `μ` is the number of
components of the closure, then the Jones polynomial vanishes at `t = -1` to the order `μ - 1` exactly.
-/

open Matrix Finset ExteriorAlgebra TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory

namespace JonesFitting

/-- The letters of a braid word as triples: two neighbouring places and a sign. -/
def letters {n : ℕ} (w : BraidWord (n + 1)) : List (Fin (n + 1) × Fin (n + 1) × ℤˣ) :=
  w.map fun l => (BraidGroup.strand l.1, BraidGroup.strandSucc l.1, l.2)

theorem letters_ne {n : ℕ} (w : BraidWord (n + 1)) : ∀ l ∈ letters w, l.1 ≠ l.2.1 := by
  intro l hl
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hl
  exact BraidGroup.strand_ne_strandSucc b.1

/-- A fixed family with `r` parameters: the hypothesis of the main theorem. -/
structure FixedFamily (K : Type*) [Field K] {n : ℕ} (w : BraidWord (n + 1)) (r : ℕ)
    (z : Fin (n + 1) ⊕ Fin (n + 1) → Gr K (Fin r)) : Prop where
  /-- All values are odd. -/
  odd : ∀ g, hat (z g) = -z g
  /-- The values at the first strand are zero. -/
  zeroA : z (Sum.inl 0) = 0
  zeroC : z (Sum.inr 0) = 0
  /-- The family is fixed by the braid. -/
  fixed : wordAct (-1 : K) (-1) z (letters w) = z
  /-- The values generate the Grassmann algebra. -/
  gen : Algebra.adjoin K (Set.range z) = ⊤

section trace

variable {R : Type*} [CommRing R] {n : ℕ} (a : Rˣ)

/-- The operator of a braid word. -/
noncomputable def opB (w : BraidWord (n + 1)) : SpM R (n + 1) :=
  opW (alp a) (gam a) (tt a) (tinv a) (letters w)

theorem spinRep_eq (w : BraidWord (n + 1)) : ∃ U : Rˣ,
    spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
      (jones (n + 1) a w.toBraid : TemperleyLieb R (jonesDelta a) (n + 1)) = (U : R) • opB a w := by
  induction w with
  | nil =>
    refine ⟨1, ?_⟩
    rw [BraidWord.toBraid_nil, map_one, Units.val_one, map_one]; simp [opB, opW, letters]
  | cons l w ih =>
    obtain ⟨U, hU⟩ := ih
    have hsp : spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) (e (jonesDelta a) l.1) =
        spinGenerator (a ^ 2) (BraidGroup.strand l.1) (BraidGroup.strandSucc l.1) := spinRep_e _ _ _
    have hc := crossing_eq a (strandSucc_val l.1)
    have h1 : ∃ U₁ : Rˣ, spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
        (jones (n + 1) a (BraidGroup.sigma l.1 ^ (l.2 : ℤ)) : TemperleyLieb R (jonesDelta a) (n + 1)) =
        (U₁ : R) • opL (alp a) (gam a) (tt a) (tinv a)
          (BraidGroup.strand l.1, BraidGroup.strandSucc l.1, l.2) := by
      rcases Int.units_eq_one_or l.2 with h | h
      · refine ⟨a, ?_⟩
        rw [h, Units.val_one, zpow_one, jones_sigma, jonesUnit_val, crossing_def, map_add, map_smul,
          map_smul, map_one, hsp, opL, if_pos rfl]
        exact hc.1
      · refine ⟨a⁻¹, ?_⟩
        rw [h, Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv, jones_sigma,
          jonesUnit_inv_val, crossing_def, map_add, map_smul, map_smul, map_one, hsp, opL,
          if_neg (show ¬ (-1 : ℤˣ) = 1 by decide)]
        exact hc.2
    obtain ⟨U₁, hU₁⟩ := h1
    refine ⟨U₁ * U, ?_⟩
    have h2 : opB a (l :: w) = opL (alp a) (gam a) (tt a) (tinv a)
        (BraidGroup.strand l.1, BraidGroup.strandSucc l.1, l.2) * opB a w := by
      simp [opB, opW, letters]
    rw [BraidWord.toBraid_cons, map_mul, Units.val_mul, map_mul, hU, h2, Units.val_mul,
      ← smul_mul_smul_comm]
    exact congrArg (· * _) hU₁

/-- The value of the Jones polynomial is a unit times the open trace of the operator. -/
theorem eval_jones_eq (hreg : IsLeftRegular (jonesDelta a)) (w : BraidWord (n + 1)) :
    ∃ U : R, IsUnit U ∧
      LaurentPolynomial.eval₂ (Int.castRingHom R) (a⁻¹ ^ 2) w.closure.jonesPolynomial =
        U * otr a (opB a w) := by
  have h1 := BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial a w
  rw [MarkovBraid.jonesTrace_def] at h1
  have h2 := neg_q_mul_markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) n
    (jones (n + 1) a w.toBraid)
  obtain ⟨U₀, hU₀⟩ := spinRep_eq a w
  rw [hU₀, openTrace_smul, openTrace_eq] at h2
  set V := LaurentPolynomial.eval₂ (Int.castRingHom R) (a⁻¹ ^ 2) w.closure.jonesPolynomial
  set U := (-a ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ w.toBraid))
  set O := (U₀ : R) * ((-((a ^ 2 : Rˣ) : R)) ^ (n + 1) * otr a (opB a w)) with hO
  have h4 : -((a ^ 2 : Rˣ) : R) * V = (U : R) * O := by
    apply hreg
    change jonesDelta a * _ = jonesDelta a * _
    rw [mul_left_comm, ← h1, mul_left_comm, h2, mul_left_comm]
  have h5 : V = -(((a ^ 2)⁻¹ : Rˣ) : R) * ((U : R) * O) := by
    have e : -(((a ^ 2)⁻¹ : Rˣ) : R) * (-((a ^ 2 : Rˣ) : R) * V) =
        (((a ^ 2)⁻¹ : Rˣ) : R) * ((a ^ 2 : Rˣ) : R) * V := by ring
    rw [← h4, e, Units.inv_mul, one_mul]
  refine ⟨-(((a ^ 2)⁻¹ : Rˣ) : R) * ((U : R) * ((U₀ : R) * (-((a ^ 2 : Rˣ) : R)) ^ (n + 1))),
    ?_, by rw [h5, hO]; ring⟩
  exact (Units.isUnit _).neg.mul ((Units.isUnit _).mul ((Units.isUnit _).mul
    ((Units.isUnit _).neg.pow _)))

/-! ### Integration by parts -/

variable (n) in
/-- The Grassmann algebra acts on the matrices. -/
noncomputable abbrev actM : Gr R (Fin (n + 1) ⊕ Fin (n + 1)) →ₐ[R] Module.End R (SpM R (n + 1)) :=
  (fermions (n := n + 1) a).act (1 + tt a)

/-- The strand of a generator. -/
def str {n : ℕ} : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1) := Sum.elim id id

theorem ratio_of_ne {l : Fin (n + 1)} (h : l ≠ 0) : ratio a n l = tt a := if_neg h

theorem ratio_zero : ratio a n 0 = (0 : R) := if_pos rfl

theorem otr_gg_zero {g : Fin (n + 1) ⊕ Fin (n + 1)} (hg : ¬ str g ≠ 0) (X : SpM R (n + 1)) :
    otr a (actM n a (gen1 R g) X) = 0 := by
  rcases g with j | j
  · have hj : j = 0 := by simpa [str] using hg
    rw [Fermions.act_inl, otr_alp, hj, ratio_zero, zero_mul]
  · have hj : j = 0 := by simpa [str] using hg
    rw [Fermions.act_inr, mul_smul_comm, otr_smul, otr_gam, hj, ratio_zero, zero_mul, mul_zero]

/-- The trace of a difference of left and right multiplication. -/
theorem otr_der {g : Fin (n + 1) ⊕ Fin (n + 1)} (hg : str g ≠ 0) : ∃ v : R, ∀ X : SpM R (n + 1),
    otr a (der1 (alp a) (gam a) eps (1 + tt a) g X) =
      (1 + tt a) * (v * otr a (actM n a (gen1 R g.swap) X)) := by
  have H := fermions (n := n + 1) a
  have htu := tt_mul_uu a
  rcases g with j | j
  · have hr := ratio_of_ne a (show j ≠ 0 from hg)
    refine ⟨-tinv a, fun X => ?_⟩
    have h1 : otr a (gam a j * eps X) = -otr a (gam a j * X) := by
      rw [← otr_eps, map_mul, H.εγ, H.εε, neg_mul, otr_neg]
    rw [Sum.swap_inl, Fermions.act_inr]
    simp only [der1, Sum.elim_inl, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, otr_sub,
      smul_mul_assoc, mul_smul_comm, otr_smul, otr_gam, hr, h1]
    linear_combination (-(1 + tt a) * (1 + tt a) * otr a (gam a j * X)) * htu
  · have hr := ratio_of_ne a (show j ≠ 0 from hg)
    refine ⟨tinv a, fun X => ?_⟩
    have h1 : otr a (alp a j * eps X) = -otr a (alp a j * X) := by
      rw [← otr_eps, map_mul, H.εα, H.εε, neg_mul, otr_neg]
    have h2 := otr_alp a j (eps X)
    rw [h1, hr] at h2
    rw [Sum.swap_inr, Fermions.act_inl]
    simp only [der1, Sum.elim_inr, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, otr_sub]
    linear_combination tinv a * h2 + (otr a (eps X * alp a j) - otr a (alp a j * X)) * htu

theorem act_top (L : List (Fin (n + 1))) (f : Gr R (Fin (n + 1) ⊕ Fin (n + 1))) (X : SpM R (n + 1)) :
    ∃ Y, actM n a (lp (gen1 R) (L.map Sum.inr) * f) X = (1 + tt a) ^ L.length • Y := by
  induction L with
  | nil => exact ⟨_, by simp; rfl⟩
  | cons j L ih =>
    obtain ⟨Y, hY⟩ := ih
    refine ⟨eps Y * gam a j, ?_⟩
    rw [List.map_cons, lp_cons, mul_assoc, map_mul, Module.End.mul_apply, hY, Fermions.act_inr,
      map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, List.length_cons, pow_succ]

end trace

/-- The coefficients in the action may be taken in the ring or in the field. -/
theorem wordAct_scalar {R K 𝔸 J : Type*} [CommRing R] [CommRing K] [Ring 𝔸] [Algebra R 𝔸] [Algebra K 𝔸]
    [DecidableEq J] (σ : R →+* K) (hf : ∀ (r : R) (b : 𝔸), r • b = σ r • b) (t u : R)
    (w : List (J × J × ℤˣ)) (z : J ⊕ J → 𝔸) :
    wordAct t u z w = wordAct (σ t) (σ u) z w := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => rw [wordAct, wordAct, ih, letterImg_scalar σ hf]

/-- **The open trace of a braid with a fixed family is divisible by a power of `1 + t`.** -/
theorem otr_dvd {K R : Type*} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {n r : ℕ} (a : Rˣ) (c : K →+* R) (res : R →+* K) (hx : 1 + tt a ≠ 0)
    (hxj : 1 + tt a ∈ Ring.jacobson R) (hres : res (1 + tt a) = 0)
    (hxr : ∀ b, ∃ b', b = c (res b) + (1 + tt a) * b') {w : BraidWord (n + 1)}
    {z : Fin (n + 1) ⊕ Fin (n + 1) → Gr K (Fin r)} (hz : FixedFamily K w r z) :
    (1 + tt a) ^ (r / 2) ∣ otr a (opB a w) := by
  classical
  have h2 : IsUnit (2 : R) := by
    have : IsUnit (2 : K) := isUnit_iff_ne_zero.2 two_ne_zero
    have h := this.map c
    rwa [map_ofNat] at h
  have htu := tt_mul_uu a
  have hrt : res (tt a) = -1 := by
    rw [map_add, map_one] at hres; linear_combination hres
  have hru : res (tinv a) = -1 := by
    have := congrArg res htu
    rw [map_mul, hrt, map_one] at this; linear_combination -this
  letI alg : Algebra R (Gr K (Fin r)) := ((algebraMap K (Gr K (Fin r))).comp res).toAlgebra'
    fun k b => Algebra.commutes (res k) b
  have hsm : ∀ (k : R) (b : Gr K (Fin r)), k • b = res k • b := fun k b => by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have hK2 : IsUnit (2 : K) := isUnit_iff_ne_zero.2 two_ne_zero
  let zb : Gr R (Fin (n + 1) ⊕ Fin (n + 1)) →ₐ[R] Gr K (Fin r) := grLift z
    (fun g h => odd_anticomm (hz.odd g) (hz.odd h)) fun g => sq_zero_of_odd hK2 (hz.odd g)
  have hzb : ∀ g, zb (gen1 R g) = z g := fun g => grLift_gg _ _ _ g
  have hzl : ∀ v, zb (ev v) = FreeAlgebra.lift R z v := by
    intro v
    have : zb.comp ev = FreeAlgebra.lift R z := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      simp [ev, hzb]
    exact DFunLike.congr_fun this v
  set s := wordSub (tt a) (tinv a) (letters w) with hs
  have hzs : ∀ v, zb (ev (s v)) = zb (ev v) := by
    intro v
    rw [hzl, hzl, hs, lift_word, wordAct_scalar res hsm, hrt, hru, hz.fixed]
  have H := fermions (n := n + 1) a
  have hN := H.normalises htu (letters w) (letters_ne w)
  set S := opB a w with hS
  have hsurj := psi_surjective h2 htu (letters w) (letters_ne w) hN.odd
  set ψ := psi hN.odd fun j => sq_zero_of_odd h2 (hN.odd (Sum.inr j)) with hψ
  have hzψ : ∀ f, zb (ψ f) = zb f := by
    intro f
    have : zb.comp ψ = zb := by
      refine gr_hom_ext fun g => ?_
      rcases g with j | j
      · simp [ψ, psi]
      · have := hzs (FreeAlgebra.ι R (Sum.inr j))
        simpa [ψ, psi, ev] using this
    exact DFunLike.congr_fun this f
  let τ : Gr R (Fin (n + 1) ⊕ Fin (n + 1)) →ₗ[R] R :=
    { toFun := fun f => otr a (actM n a f S)
      map_add' := fun f g => by rw [map_add, LinearMap.add_apply, otr_add]
      map_smul' := fun k f => by rw [map_smul, LinearMap.smul_apply, otr_smul]; rfl }
  have hτ1 : τ 1 = otr a S := by change otr a (actM n a 1 S) = _; rw [map_one]; rfl
  have hcard : Fintype.card {g : Fin (n + 1) ⊕ Fin (n + 1) // str g ≠ 0} = 2 * n := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
    simp only [str, Sum.elim_inl, Sum.elim_inr, id, Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]; ring
  rw [← hτ1]
  refine point_count (P := fun g => str g ≠ 0) (N := n) c res hx hxr hz.odd ?_ hz.gen zb.toRingHom hzb
    (fun k => zb.commutes k) ?_ ?_ hcard
    (L₀ := ((List.finRange n).map Fin.succ).map Sum.inr) ?_ ?_ ?_
  · rintro (j | j) hg
    · rw [show j = 0 by simpa [str] using hg]; exact hz.zeroA
    · rw [show j = 0 by simpa [str] using hg]; exact hz.zeroC
  · intro g hg f
    change otr a (actM n a (gen1 R g * f) S) = 0
    rw [map_mul, Module.End.mul_apply]; exact otr_gg_zero a hg _
  · intro g hg
    obtain ⟨v, hv⟩ := otr_der (n := n) a hg
    let q : Free R (Fin (n + 1)) := FreeAlgebra.ι R g.swap - s (FreeAlgebra.ι R g.swap)
    obtain ⟨f₀, f₁, hf, hf₀⟩ := H.regular hxj hN
      (fun j => sq_zero_of_odd h2 (hN.odd (Sum.inr j))) hsurj q
    have hder : der1 (alp a) (gam a) eps (1 + tt a) g S = actM n a (f₀ + (1 + tt a) • f₁) S := by
      refine Eq.trans ?_ hf
      have h3 : rhoF (alp a) (gam a) (1 + tt a) q * S =
          gen (alp a) (gam a) (1 + tt a) g.swap * S - S * gen (alp a) (gam a) (1 + tt a) g.swap := by
        have h4 := hN.conj (FreeAlgebra.ι R g.swap)
        have h5 : rhoF (alp a) (gam a) (1 + tt a) (FreeAlgebra.ι R g.swap) =
            gen (alp a) (gam a) (1 + tt a) g.swap := by simp [rhoF]
        rw [h5] at h4
        rw [map_sub, sub_mul, h5]
        exact congrArg _ h4.symm
      refine Eq.trans ?_ h3.symm
      have h6 : eps S = S := hN.even
      rcases g with j | j <;>
        simp only [der1, gen, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr,
          LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply,
          LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, h6]
    refine ⟨-f₀, v • gen1 R g.swap - f₁, ?_, fun h => ?_⟩
    · change zb (-f₀) = 0
      rw [map_neg, ← hzψ, hf₀, map_sub, map_sub, hzs, sub_self, neg_zero]
    · have h7 := congrArg (otr a) (H.der1_act (x := 1 + tt a) g h S)
      rw [hv, otr_add, otr_smul, hder, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
        ← map_mul, odd_mul (hat_gg _)] at h7
      change (1 + tt a) * (v * τ _) = (1 + tt a) * τ _ + τ _ at h7
      have h8 : τ (hat h * (f₀ + (1 + tt a) • f₁)) = τ (hat h * f₀) + (1 + tt a) * τ (hat h * f₁) := by
        rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
      have h9 : τ (hat h * (v • gen1 R g.swap - f₁)) = v * τ (hat h * gen1 R g.swap) - τ (hat h * f₁) := by
        rw [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
      rw [h9, mul_neg, map_neg]
      rw [h8] at h7
      linear_combination -h7
  · exact ((List.nodup_finRange n).map (Fin.succ_injective n)).map Sum.inr_injective
  · intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := hg
    exact Fin.succ_ne_zero i
  · intro f
    obtain ⟨Y, hY⟩ := act_top a ((List.finRange n).map Fin.succ) f S
    change _ ∣ otr a (actM n a _ S)
    rw [hY, otr_smul]
    simp

/-! ### The Jones polynomial -/

open PowerSeries in
/-- Over a field with a fourth root of `-1` there is a unit `a` with `a⁻⁴ = x - 1`. -/
theorem exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ a : K⟦X⟧ˣ, tt a = X - 1 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 4) (by norm_num)
  let b : K⟦X⟧ := PowerSeries.C ζ * rescale (-1 : K) (binomialSeries K (1 / 4 : ℚ))
  have hb : b ^ 4 = X - 1 := by
    have h1 : binomialSeries K (1 / 4 : ℚ) ^ 4 = 1 + X := by
      have h2 : ∀ q : ℚ, binomialSeries K q ^ 4 = binomialSeries K (q + q + q + q) := fun q => by
        simp only [binomialSeries_add]; ring
      rw [h2, show (1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
        binomialSeries_nat, pow_one]
    rw [mul_pow, ← map_pow, ← map_pow, h1, hζ, map_add, map_one, rescale_X]
    simp; ring
  have hu : IsUnit b := by
    refine (isUnit_pow_iff (n := 4) (by norm_num)).1 ?_
    rw [hb, PowerSeries.isUnit_iff_constantCoeff]; simp
  refine ⟨hu.unit⁻¹, ?_⟩
  rw [tt, inv_inv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, hb]

/-- A fixed family stays one after an extension of the field. -/
theorem FixedFamily.extend {K K' : Type*} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K K'] {n r : ℕ}
    {w : BraidWord (n + 1)} {z : Fin (n + 1) ⊕ Fin (n + 1) → Gr K (Fin r)}
    (hz : FixedFamily K w r z) : ∃ z', FixedFamily K' w r z' := by
  obtain ⟨F, hF, hF'⟩ := exists_grLift (G := Fin r) (algebraMap K K') (gen1 K') hat_gg gg_mul_self
  have hFs : ∀ (k : K) b, F (k • b) = algebraMap K K' k • F b := fun k b => by
    rw [Algebra.smul_def, map_mul, hF', ← Algebra.smul_def]
  have hFhat : ∀ b, F (hat b) = hat (F b) := by
    intro b
    induction b using gr_induction with
    | h1 k => rw [AlgHom.commutes, hF', AlgHom.commutes]
    | h2 a b ha hb => simp only [map_add, ha, hb]
    | h3 k a ha => rw [map_smul, hFs, hFs, map_smul, ha]
    | h4 i a ha => simp only [map_mul, hat_gg, map_neg, hF, ha]
  have hw : ∀ (L : List (Fin (n + 1) × Fin (n + 1) × ℤˣ)) (z : Fin (n + 1) ⊕ Fin (n + 1) → Gr K (Fin r)),
      wordAct (-1 : K') (-1) (fun g => F (z g)) L = fun g => F (wordAct (-1 : K) (-1) z L g) := by
    intro L
    induction L with
    | nil => intro z; rfl
    | cons l L ih =>
      intro z
      rw [wordAct, wordAct, ← ih]
      congr 1
      funext g
      rw [map_letterImg F (algebraMap K K') hFs]; simp
  refine ⟨fun g => F (z g), fun g => by rw [← hFhat, hz.odd, map_neg], by rw [hz.zeroA, map_zero],
    by rw [hz.zeroC, map_zero], by rw [hw, hz.fixed], ?_⟩
  have h1 : ∀ b, F b ∈ Algebra.adjoin K' (Set.range fun g => F (z g)) := by
    intro b
    have hb : b ∈ Algebra.adjoin K (Set.range z) := by rw [hz.gen]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem b hb => obtain ⟨g, rfl⟩ := hb; exact Algebra.subset_adjoin ⟨g, rfl⟩
    | algebraMap k => rw [hF']; exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  rw [eq_top_iff]
  intro b _
  induction b using gr_induction with
  | h1 k => exact Subalgebra.algebraMap_mem _ _
  | h2 a b ha hb => exact Subalgebra.add_mem _ (ha trivial) (hb trivial)
  | h3 k a ha => exact Subalgebra.smul_mem _ (ha trivial) _
  | h4 i a ha =>
    refine Subalgebra.mul_mem _ ?_ (ha trivial)
    rw [← hF]; exact h1 _

open PowerSeries in
/-- **Divisibility.** If a braid word has a fixed family with `r` parameters over a field of
characteristic zero, then the Jones polynomial of its closure is divisible by `(1 + t) ^ (r / 2)`. -/
theorem X_pow_dvd_of_fixedFamily {K : Type*} [Field K] [CharZero K] {n r : ℕ} (w : BraidWord (n + 1))
    {z : Fin (n + 1) ⊕ Fin (n + 1) → Gr K (Fin r)} (hz : FixedFamily K w r z) {m : ℤ}
    {c : Polynomial ℤ} (hV : IsExpansion w.closure.jonesPolynomial m c) :
    (Polynomial.X : Polynomial ℤ) ^ (r / 2) ∣ c := by
  let K' := AlgebraicClosure K
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  obtain ⟨z', hz'⟩ := hz.extend (K' := K')
  obtain ⟨a, ha⟩ := exists_root K'
  have hx : 1 + tt a = (X : K'⟦X⟧) := by rw [ha]; ring
  have h1 := otr_dvd a (PowerSeries.C (R := K')) constantCoeff (by rw [hx]; exact X_ne_zero)
    (by
      rw [hx, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff]
      simp)
    (by rw [hx]; simp) (fun b => by
      obtain ⟨b', hb'⟩ := (PowerSeries.X_dvd_iff (φ := b - PowerSeries.C (constantCoeff b))).2
        (by simp)
      exact ⟨b', by rw [hx, ← hb']; ring⟩) hz'
  rw [hx] at h1
  have hd : jonesDelta a = -((a ^ 2 : K'⟦X⟧ˣ) : K'⟦X⟧) * X := by
    rw [← hx, tt, jonesDelta_def, neg_mul, mul_add, mul_one, ← Units.val_mul]
    have : a ^ 2 * a⁻¹ ^ 4 = a⁻¹ ^ 2 := by
      rw [show a⁻¹ ^ 4 = a⁻¹ ^ 2 * a⁻¹ ^ 2 by rw [← pow_add], ← mul_assoc, ← mul_pow,
        mul_inv_cancel, one_pow, one_mul]
    rw [this]; simp
  have hreg : IsLeftRegular (jonesDelta a) := by
    refine (IsRegular.of_ne_zero ?_).left
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.2 (Units.ne_zero _)) X_ne_zero
  obtain ⟨U, hU, h2⟩ := eval_jones_eq a hreg w
  have h3 : X ^ (r / 2) ∣ LaurentPolynomial.eval₂ (Int.castRingHom K'⟦X⟧) (a⁻¹ ^ 2)
      w.closure.jonesPolynomial := by rw [h2]; exact h1.mul_left _
  have h4 : LaurentPolynomial.eval₂ (Int.castRingHom K'⟦X⟧) (a⁻¹ ^ 2)
      (c.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2 + 1)) =
      ((c.map (Int.castRingHom K') : Polynomial K') : K'⟦X⟧) := by
    have e : ((LaurentPolynomial.eval₂ (Int.castRingHom K'⟦X⟧) (a⁻¹ ^ 2)).comp
        (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 2 + 1))) =
        (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (Int.castRingHom K')) := by
      refine Polynomial.ringHom_ext (fun r => by simp) ?_
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_add,
        map_one, LaurentPolynomial.eval₂_T, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.coe_X]
      rw [← hx, tt, add_comm]
      congr 2
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul]
    exact RingHom.congr_fun e c
  rw [hV, map_mul, LaurentPolynomial.eval₂_T, h4, Units.dvd_mul_left] at h3
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  have h5 := (PowerSeries.X_pow_dvd_iff.1 h3) i hi
  rw [Polynomial.coeff_coe, Polynomial.coeff_map] at h5
  simpa using h5

/-- **Theorem 1 with Lemma 4 as a hypothesis.** Let `w` be a braid word whose closure has `μ`
components and suppose that it has a fixed family with `2 (μ - 1)` parameters. Write the Jones polynomial of the
closure as `T ^ m * c (t + 1)`. Then `(t + 1) ^ (μ - 1)` divides `c`, the coefficient `c_{μ-1}` is odd, and
`(t + 1) ^ μ` does not divide `c`: the order of vanishing at `t = -1` is `μ - 1` exactly. -/
theorem order_eq_of_fixedFamily {K : Type*} [Field K] [CharZero K] {n : ℕ} (w : BraidWord (n + 1))
    {z : Fin (n + 1) ⊕ Fin (n + 1) → Gr K (Fin (2 * (numComponents w - 1)))}
    (hz : FixedFamily K w (2 * (numComponents w - 1)) z) {m : ℤ} {c : Polynomial ℤ}
    (hV : IsExpansion w.closure.jonesPolynomial m c) :
    Polynomial.X ^ (numComponents w - 1) ∣ c ∧ Odd (c.coeff (numComponents w - 1)) ∧
      ¬ Polynomial.X ^ numComponents w ∣ c := by
  have h1 := X_pow_dvd_of_fixedFamily w hz hV
  rw [Nat.mul_div_cancel_left _ (by norm_num)] at h1
  exact ⟨h1, odd_coeff_of_X_pow_dvd w hV h1, not_X_pow_dvd w hV h1⟩

/-- **The quotient.** Under the same hypothesis the Jones polynomial is the Jones polynomial of the trivial link
with `μ` components times a Laurent polynomial `W` in `t` with `W(1) = 1` and `W(-1)` odd. -/
theorem quotient_of_fixedFamily {K : Type*} [Field K] [CharZero K] {n : ℕ} (w : BraidWord (n + 1))
    {z : Fin (n + 1) ⊕ Fin (n + 1) → Gr K (Fin (2 * (numComponents w - 1)))}
    (hz : FixedFamily K w (2 * (numComponents w - 1)) z) :
    ∃ W : LaurentPolynomial ℤ, w.closure.jonesPolynomial =
        (BraidWord.closure ([] : BraidWord (numComponents w - 1 + 1))).jonesPolynomial * inT W ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 W = 1 ∧
      Odd (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) W) := by
  obtain ⟨m, c, hV⟩ := exists_isExpansion w
  exact exists_quotient w hV (order_eq_of_fixedFamily w hz hV).1

end JonesFitting
