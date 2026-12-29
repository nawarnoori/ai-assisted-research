import JonesFitting.Reach
import JonesFitting.Level

/-!
# The prime `3`: Theorem 1.6 and the lower bounds of Theorem 1.7 for closed braids

`d` is the dimension of `H ⊗ 𝔽₃`. The proof is by induction on `d` over all braids with a fixed number
of strands, as in Section 9 of the paper, but it uses closed braids only.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory Module

namespace JonesFitting

variable {n : ℕ}

/-! ### After raising the exponents: `9 ^ (d - 2 j)` divides `c_j` -/

/-- The condition reached in `exists_raise`. -/
def Raised (b : BraidGroup (n + 1)) : Prop :=
  ∀ x y, Fixed b x → Fixed b y → (9 : ℤ) ∣ om x (y - bz b *ᵥ y)

theorem om_eq_dot {R : Type*} [CommRing R] (w v : Fin (n + 1) → R) :
    om w v = ∑ j, om w (Pi.single j 1) * v j := by
  rw [om_skew w v, om, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [om_skew w, om_single, neg_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- For a raised braid and a vector `x` fixed modulo `3`, the functional `om (x, ·)` can be changed by
a multiple of `3` so that it vanishes modulo `9` on the image of `1 - B`. -/
theorem exists_correction {b : BraidGroup (n + 1)} (hb : Raised b) {x : Fin (n + 1) → ℤ}
    (hx : Fixed b x) : ∃ t : Fin (n + 1) → ℤ, ∀ z : Fin (n + 1) → ℤ,
      (9 : ℤ) ∣ om x (z - bz b *ᵥ z) - 3 * (t ⬝ᵥ (z - bz b *ᵥ z)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  choose q hq using fun j => three_dvd_om hx (Pi.single j 1)
  -- the functional divided by `3`
  have hq' : ∀ z : Fin (n + 1) → ℤ, om x (z - bz b *ᵥ z) = 3 * (q ⬝ᵥ z) := by
    intro z
    let φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun z => om x (z - bz b *ᵥ z)
        map_add' := fun u v => by
          rw [Matrix.mulVec_add, ← om_add_right]; congr 1; abel
        map_smul' := fun r u => by
          rw [Matrix.mulVec_smul, ← smul_sub, om_smul_right]; rfl }
    have h := LinearMap.pi_apply_eq_sum_univ φ z
    change om x (z - bz b *ᵥ z) = _ at h
    rw [h, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : φ (fun k => if j = k then 1 else 0) = 3 * q j := by
      rw [← hq j]
      change om x _ = om x _
      have : (fun k : Fin (n + 1) => if j = k then (1 : ℤ) else 0) = Pi.single j 1 := by
        funext k; simp [Pi.single_apply, eq_comm]
      rw [this]
    rw [h2, smul_eq_mul]; ring
  let f := (1 - b3 b).mulVecLin
  let ψ : Module.Dual (ZMod 3) (Fin (n + 1) → ZMod 3) :=
    (dotProductBilin (ZMod 3) (ZMod 3) (fun j => (q j : ZMod 3)))
  have hcast : ∀ u v : Fin (n + 1) → ℤ,
      ((u ⬝ᵥ v : ℤ) : ZMod 3) = (fun j => (u j : ZMod 3)) ⬝ᵥ (fun j => (v j : ZMod 3)) := by
    intro u v; simp [dotProduct]
  have hψ : ψ ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    obtain ⟨z, rfl⟩ := exists_lift v
    have hz : Fixed b z := by
      rw [fixed_iff]
      have h1 : (1 - b3 b) *ᵥ (fun i => (z i : ZMod 3)) = 0 := hv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1.symm
    have h1 := hb x z hx hz
    rw [hq'] at h1
    have h2 : (3 : ℤ) ∣ q ⬝ᵥ z := by omega
    change (fun j => (q j : ZMod 3)) ⬝ᵥ (fun j => (z j : ZMod 3)) = 0
    rw [← hcast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (by exact_mod_cast h2)
  obtain ⟨θ, hθ⟩ := hψ
  choose t ht using fun j => ZMod.intCast_surjective (θ (Pi.single j 1))
  refine ⟨t, fun z => ?_⟩
  have h1 : ((q ⬝ᵥ z : ℤ) : ZMod 3) = ((t ⬝ᵥ (z - bz b *ᵥ z) : ℤ) : ZMod 3) := by
    rw [hcast, hcast]
    have h2 := LinearMap.congr_fun hθ (fun j => (z j : ZMod 3))
    change θ ((1 - b3 b) *ᵥ (fun j => (z j : ZMod 3))) =
      (fun j => (q j : ZMod 3)) ⬝ᵥ (fun j => (z j : ZMod 3)) at h2
    rw [← h2, Matrix.sub_mulVec, Matrix.one_mulVec, b3, map_mulVec_cast]
    have h3 : (fun j => (((z - bz b *ᵥ z) j : ℤ) : ZMod 3)) =
        (fun j => (z j : ZMod 3)) - fun i => (((bz b *ᵥ z) i : ℤ) : ZMod 3) := by
      funext j; simp
    rw [h3]
    generalize (fun j => (z j : ZMod 3)) - (fun i => (((bz b *ᵥ z) i : ℤ) : ZMod 3)) = v
    rw [LinearMap.pi_apply_eq_sum_univ θ v, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (fun k : Fin (n + 1) => if j = k then (1 : ZMod 3) else 0) = Pi.single j 1 := by
      funext k; simp [Pi.single_apply, eq_comm]
    rw [this, ht, smul_eq_mul, mul_comm]
  have h2 : (3 : ℤ) ∣ q ⬝ᵥ z - t ⬝ᵥ (z - bz b *ᵥ z) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (q ⬝ᵥ z - t ⬝ᵥ (z - bz b *ᵥ z)) 3).1 (by
      push_cast; rw [h1, sub_self])
    exact_mod_cast this
  rw [hq']
  omega

theorem om_sum_left {R ι : Type*} [CommRing R] (s : Finset ι) (g : ι → R)
    (V : ι → Fin (n + 1) → R) (v : Fin (n + 1) → R) :
    om (∑ k ∈ s, g k • V k) v = ∑ k ∈ s, g k * om (V k) v := by
  let φ : (Fin (n + 1) → R) →+ R :=
    { toFun := fun u => om u v, map_zero' := by simp [om], map_add' := fun a b => om_add_left a b v }
  change φ _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => om_smul_left _ _ _

/-- The vectors that a braid fixes modulo `3` and whose first coordinate is zero. -/
def fix0 (b : BraidGroup (n + 1)) : Submodule (ZMod 3) (Fin (n + 1) → ZMod 3) :=
  LinearMap.ker (b3 b - 1).mulVecLin ⊓ LinearMap.ker (LinearMap.proj 0)

theorem fx_le_fix0 (b : BraidGroup (n + 1)) : fx b ≤ finrank (ZMod 3) (fix0 b) + 1 := by
  let K := LinearMap.ker (b3 b - 1).mulVecLin
  let ev : K →ₗ[ZMod 3] ZMod 3 := (LinearMap.proj 0).comp K.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker ev
  have h2 : finrank (ZMod 3) (LinearMap.range ev) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range ev)
  have h3 : fx b = finrank (ZMod 3) K := rfl
  have h4 : (LinearMap.ker ev).map K.subtype ≤ fix0 b := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  have h5 := Submodule.finrank_mono h4
  rw [Submodule.finrank_map_subtype_eq] at h5
  omega

/-- If the braid is raised and fixes a space of dimension `d + 1` modulo `3`, the cokernel of `B - 1`
maps onto at least `d + 1` copies of `ℤ / 9`. -/
theorem exists_surjective (w : BraidWord (n + 1)) (hb : Raised w.toBraid) (d : ℕ)
    (hd : d + 1 ≤ fx w.toBraid) : ∃ D, d ≤ D ∧
    ∃ φ : colouringModule w →ₗ[ℤ] (∀ _ : Fin (D + 1), ℤ ⧸ Ideal.span {(9 : ℤ)}),
      Function.Surjective φ := by
  refine ⟨finrank (ZMod 3) (fix0 w.toBraid), by have := fx_le_fix0 w.toBraid; omega, ?_⟩
  set D := finrank (ZMod 3) (fix0 w.toBraid)
  let β := Module.finBasis (ZMod 3) (fix0 w.toBraid)
  choose x hx using fun i => exists_lift (β i : Fin (n + 1) → ZMod 3)
  have hxF : ∀ i, Fixed w.toBraid (x i) := fun i => by
    rw [fixed_iff, hx]; exact mem_fix.1 (β i).2.1
  choose t ht using fun i => exists_correction hb (hxF i)
  let alt : Fin (n + 1) → ℤ := fun k => (-1) ^ (k : ℕ)
  -- the rows of the map to `ℤ / 9`
  let row : Fin (D + 1) → Fin (n + 1) → ℤ :=
    Fin.cons alt fun i j => om (x i) (Pi.single j 1) - 3 * t i j
  have hrow0 : ∀ v, row 0 ⬝ᵥ v = alt ⬝ᵥ v := fun v => rfl
  have hrowS : ∀ i v, row (Fin.succ i) ⬝ᵥ v = om (x i) v - 3 * (t i ⬝ᵥ v) := by
    intro i v
    rw [om_eq_dot, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [row, Fin.cons_succ]; ring
  have hkill : ∀ k z, (9 : ℤ) ∣ row k ⬝ᵥ (z - bz w.toBraid *ᵥ z) := by
    intro k z
    refine Fin.cases ?_ (fun i => ?_) k
    · have h := geom_vecMul_burau_sub_one (-1 : ℤˣ) w.toBraid
      simp only [Units.val_neg, Units.val_one] at h
      have h2 : alt ⬝ᵥ ((bz w.toBraid - 1) *ᵥ z) = 0 := by
        rw [Matrix.dotProduct_mulVec]
        exact (congrArg (· ⬝ᵥ z) h).trans (zero_dotProduct _)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h2
      rw [hrow0, dotProduct_sub]
      exact ⟨0, by linarith⟩
    · rw [hrowS]; exact ht i z
  -- the rows are independent modulo `3`
  let A : Matrix (Fin (D + 1)) (Fin (n + 1)) (ZMod 3) := Matrix.of fun k j => (row k j : ZMod 3)
  have hind : LinearIndependent (ZMod 3) A.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let s : fix0 w.toBraid := ∑ i, g (Fin.succ i) • β i
    have hs0 : (s : Fin (n + 1) → ZMod 3) 0 = 0 := s.2.2
    have hsval : (s : Fin (n + 1) → ZMod 3) =
        ∑ i, g (Fin.succ i) • fun j => (x i j : ZMod 3) := by
      simp only [s, hx, Submodule.coe_sum, Submodule.coe_smul]
    have h1 : ∀ j : Fin (n + 1),
        g 0 * (-1) ^ (j : ℕ) + om (s : Fin (n + 1) → ZMod 3) (Pi.single j 1) = 0 := by
      intro j
      have h2 := congrFun hg j
      rw [Finset.sum_apply, Fin.sum_univ_succ] at h2
      rw [hsval, om_sum_left]
      refine Eq.trans ?_ h2
      congr 1
      · simp [A, row, alt, Matrix.row]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h3 : (3 : ZMod 3) = 0 := rfl
        have h4 : (fun k => (((Pi.single j 1 : Fin (n + 1) → ℤ) k : ℤ) : ZMod 3)) =
            Pi.single j 1 := by
          funext k; simp only [Pi.single_apply]; split_ifs <;> simp
        simp only [A, row, Matrix.row, of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [om_cast, h4, h3]; ring
    have h2 : ∀ v : Fin (n + 1) → ZMod 3,
        g 0 * (∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * v j) + om (s : Fin (n + 1) → ZMod 3) v = 0 := by
      intro v
      rw [om_eq_dot, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      linear_combination v j * h1 j
    have hs : ∀ k (hk : k < n + 1), (s : Fin (n + 1) → ZMod 3) ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hs0
      | succ k ih =>
        intro hk
        have h3 := h2 (uv (ZMod 3) (n + 1) k)
        have h4 : ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * uv (ZMod 3) (n + 1) k j = 0 := by
          rw [uv_eq hk]
          simp only [Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_succ]
          ring
        rw [h4, om_skew, om_uv hk, ih (by omega)] at h3
        simpa using h3
    have hsz : s = 0 := Subtype.ext (funext fun j => hs j j.2)
    have hg0 : g 0 = 0 := by
      have h3 := h1 0
      rw [hsz] at h3
      simpa [om] using h3
    intro k
    refine Fin.cases hg0 (fun i => ?_) k
    exact Fintype.linearIndependent_iff.1 β.linearIndependent (fun i => g (Fin.succ i)) hsz i
  have hsurj3 : ∀ v : Fin (D + 1) → ZMod 3, ∃ u, A *ᵥ u = v := by
    have h1 : A.rank = Fintype.card (Fin (D + 1)) := hind.rank_matrix
    have h2 : LinearMap.range A.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, h1]; simp)
    intro v
    exact LinearMap.range_eq_top.1 h2 v
  have hsurj3' : ∀ v : Fin (D + 1) → ℤ, ∃ (u : Fin (n + 1) → ℤ) (v' : Fin (D + 1) → ℤ),
      ∀ k, v k = row k ⬝ᵥ u + 3 * v' k := by
    intro v
    obtain ⟨u, hu⟩ := hsurj3 fun k => (v k : ZMod 3)
    obtain ⟨u, rfl⟩ := exists_lift u
    have : ∀ k, (3 : ℤ) ∣ v k - row k ⬝ᵥ u := fun k => by
      have h1 := congrFun hu k
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (v k - row k ⬝ᵥ u) 3).1 (by
        push_cast
        rw [← h1, sub_eq_zero]
        simp [A, Matrix.mulVec, dotProduct])
      exact_mod_cast this
    choose v' hv' using this
    exact ⟨u, v', fun k => by rw [← hv']; ring⟩
  let Φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] (∀ _ : Fin (D + 1), ℤ ⧸ Ideal.span {(9 : ℤ)}) :=
    LinearMap.pi fun k => (Submodule.mkQ (Ideal.span {(9 : ℤ)})) ∘ₗ dotProductBilin ℤ ℤ (row k)
  have hΦ : ∀ u k, Φ u k = Submodule.Quotient.mk (row k ⬝ᵥ u) := fun u k => rfl
  refine ⟨Submodule.liftQ _ Φ ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun k => ?_)
    rw [hΦ]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 ?_)
    have h := hkill k z
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, ← neg_sub, dotProduct_neg]
    exact (dvd_neg.2 h)
  · intro y
    choose v hv using fun k => Submodule.mkQ_surjective _ (y k)
    obtain ⟨u, v', h1⟩ := hsurj3' v
    obtain ⟨u', v'', h2⟩ := hsurj3' v'
    refine ⟨Submodule.Quotient.mk (u + (3 : ℤ) • u'), ?_⟩
    change Φ (u + (3 : ℤ) • u') = y
    funext k
    rw [hΦ, ← hv k, Submodule.mkQ_apply]
    refine (Submodule.Quotient.eq _).2 (Ideal.mem_span_singleton.2 ⟨-v'' k, ?_⟩)
    rw [h1 k, h2 k, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- For a raised braid, `9 ^ (d - 2 j)` divides `c_j`. -/
theorem nine_pow_dvd (w : BraidWord (n + 1)) (hb : Raised w.toBraid) (d : ℕ)
    (hd : d + 1 ≤ fx w.toBraid) (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion w.closure.jonesPolynomial m c) (j : ℕ) :
    (9 : ℤ) ^ (d - 2 * j) ∣ c.coeff j := by
  obtain ⟨D, hD, φ, hφ⟩ := exists_surjective w hb d hd
  have h1 := minorIdeal_le_minorsIdeal _ _ (coeff_mem_minorIdeal w m c hV j)
  have h2 : c.coeff j ∈ fittingIdeal ℤ (colouringModule w) (2 * j + 1) := by
    rw [fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _), Submodule.ker_mkQ,
      Module.finrank_fin_fun, show n + 1 - (2 * j + 1) = n - 2 * j by omega]
    exact h1
  have h3 := fittingIdeal_le_of_surjective hφ _ h2
  rw [fittingIdeal_pi_cyclic (fun _ : Fin (D + 1) => (9 : ℤ))] at h3
  have h4 : c.coeff j ∈ Ideal.span {(9 : ℤ) ^ (D + 1 - (2 * j + 1))} := by
    refine (Ideal.span_le.2 ?_) h3
    rintro _ ⟨g, rfl⟩
    simp
  exact (pow_dvd_pow _ (by omega)).trans (Ideal.mem_span_singleton.1 h4)

/-! ### The value at the sixth root of unity -/

/-- The complex unit `e^{-iπ/12}`. -/
noncomputable def aSix : ℂˣ :=
  ⟨Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I), Complex.exp ((Real.pi / 12 : ℝ) * Complex.I),
    by rw [← Complex.exp_add]; simp, by rw [← Complex.exp_add]; simp⟩

theorem aSix_inv : ((aSix⁻¹ : ℂˣ) : ℂ) = Complex.exp ((Real.pi / 12 : ℝ) * Complex.I) := rfl

/-- `t = a⁻⁴` is `e^{iπ/3}`. -/
theorem aSix_inv_pow : ((aSix⁻¹ : ℂˣ) : ℂ) ^ 4 = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  rw [aSix_inv, ← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * ((Real.pi / 12 : ℝ) * Complex.I) = (Real.pi / 3 : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

theorem aSix_root : 1 - ((aSix⁻¹ : ℂˣ) : ℂ) ^ 4 + (((aSix⁻¹ : ℂˣ) : ℂ) ^ 4) ^ 2 = 0 := by
  rw [aSix_inv_pow]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (Complex.I ^ 2 / 4) * h3 + 3 / 4 * Complex.I_sq

theorem special_aSix : Special aSix where
  conj := by
    change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  root := by linear_combination aSix_root

theorem isXi_aSix : IsXi (1 + ((aSix⁻¹ : ℂˣ) : ℂ) ^ 4) where
  sq := by linear_combination aSix_root
  conj := by
    rw [aSix_inv_pow, map_add, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one,
      map_div₀, map_one, map_ofNat]
    ring

theorem card_fix (b : BraidGroup (n + 1)) :
    Fintype.card {z : Fin (n + 1) → ZMod 3 // b3 b *ᵥ z = z} = 3 ^ fx b := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 3)
    (V := LinearMap.ker (b3 b - 1).mulVecLin)
  rw [Nat.card_zmod] at h
  rw [fx, ← h, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z => mem_fix.symm)

/-- The size of the polynomial `c` at `ξ = 1 + e^{iπ/3}`. -/
theorem norm_aeval (w : BraidWord (n + 1)) (d : ℕ) (hd : fx w.toBraid = d + 1) (m : ℤ)
    (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    ‖Polynomial.aeval (1 + ((aSix⁻¹ : ℂˣ) : ℂ) ^ 4) c‖ ^ 2 = 3 ^ d := by
  have h := normSq_jones special_aSix n w
  rw [card_fix, hd] at h
  have hc : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (aSix⁻¹ ^ 2)
      (c.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2 + 1)) =
      Polynomial.aeval (1 + ((aSix⁻¹ : ℂˣ) : ℂ) ^ 4) c := by
    have e : ((LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (aSix⁻¹ ^ 2)).comp
        (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 2 + 1))) =
        (Polynomial.aeval (1 + ((aSix⁻¹ : ℂˣ) : ℂ) ^ 4) : Polynomial ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine Polynomial.ringHom_ext (fun r => by simp) ?_
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_add,
        map_one, LaurentPolynomial.eval₂_T]
      rw [add_comm]
      change _ = Polynomial.aeval _ Polynomial.X
      rw [Polynomial.aeval_X]
      congr 1
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul]
      push_cast; norm_num
    exact RingHom.congr_fun e c
  have hna : ‖((aSix⁻¹ : ℂˣ) : ℂ)‖ = 1 := by rw [aSix_inv]; exact Complex.norm_exp_ofReal_mul_I _
  have hu : ‖(((aSix⁻¹ ^ 2) ^ m : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_pow_eq_pow_val, norm_pow, hna, one_pow,
      _root_.one_zpow]
  rw [hV, map_mul, LaurentPolynomial.eval₂_T, hc, norm_mul, hu, one_mul] at h
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ (3 : ℝ) d] at h
  linarith

/-! ### The induction -/

theorem fixed_moveGroup {h : BraidGroup (n + 1)} (hh : h ∈ moveGroup n) (b : BraidGroup (n + 1))
    (x : Fin (n + 1) → ℤ) : Fixed (h * b) x ↔ Fixed b x := by
  rw [fixed_iff, fixed_iff, b3_mul, b3_moveGroup hh, one_mul]

theorem Kd_zero : Kd 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_Kd]
  intro j
  have : ee 0 j = 0 := by unfold ee ff; split_ifs <;> omega
  rw [this, pow_zero]; exact one_dvd _

/-- The theorem for a raised braid. -/
theorem raised_mem (w : BraidWord (n + 1)) (hb : Raised w.toBraid) (d : ℕ)
    (hd : fx w.toBraid = d + 1) (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion w.closure.jonesPolynomial m c) : (c : PowerSeries ℤ) ∈ Kd d := by
  rw [mem_Kd]
  intro j
  rw [Polynomial.coeff_coe]
  have h9 := nine_pow_dvd w hb d hd.ge m c hV
  have h93 : ∀ k, (9 : ℤ) ^ k = 3 ^ (2 * k) := fun k => by rw [pow_mul]; norm_num
  by_cases h1 : 2 * j < d
  · have h2 := h9 j
    rw [h93] at h2
    refine (pow_dvd_pow _ ?_).trans h2
    unfold ee ff; split_ifs <;> omega
  · by_cases h2 : j < ff d
    · have h3 := three_dvd_coeff isXi_aSix (norm_aeval w d hd m c hV) (fun i _ => h9 i) j
        (by unfold ff at h2; omega) (by unfold ff at h2; omega)
      have h4 : ee d j ≤ 1 := by unfold ee ff at *; split_ifs <;> omega
      refine (pow_dvd_pow _ h4).trans (by simpa using h3)
    · have h4 : ee d j = 0 := by unfold ee ff at *; split_ifs <;> omega
      rw [h4, pow_zero]; exact one_dvd _

theorem OT_mem_KB : ∀ (d : ℕ) (b : BraidGroup (n + 1)), d + 1 ≤ fx b → OT b ∈ KB d := by
  intro d
  induction d with
  | zero => intro b _; rw [KB, Kd_zero, Ideal.map_top]; trivial
  | succ d ih =>
    intro b hb
    obtain ⟨h, hh, hr⟩ := exists_raise b
    rw [← OT_moveGroup ih hh b hb]
    have hfx : fx (h * b) = fx b := fx_mul_of_b3 (b3_moveGroup hh) b
    have hraised : Raised (h * b) := fun x y hx hy =>
      hr x y ((fixed_moveGroup hh b x).1 hx) ((fixed_moveGroup hh b y).1 hy)
    obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective (h * b)
    obtain ⟨m, c, hV⟩ := exists_isExpansion w
    rw [← hw] at hfx hraised ⊢
    obtain ⟨D, hD⟩ : ∃ D, fx w.toBraid = D + 1 := ⟨fx b - 1, by omega⟩
    refine (OT_mem_iff w m c hV _).2 (Kd_anti (show d + 1 ≤ D by omega) ?_)
    exact raised_mem w hraised D hD m c hV

/-- The theorem in terms of the number of fixed vectors. -/
theorem three_pow_dvd_of_fx (w : BraidWord (n + 1)) (d : ℕ) (hd : fx w.toBraid = d + 1) (m : ℤ)
    (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) (j : ℕ) :
    (3 : ℤ) ^ ee d j ∣ c.coeff j := by
  have h := (OT_mem_iff w m c hV _).1 (OT_mem_KB d w.toBraid hd.ge)
  have := mem_Kd.1 h j
  rwa [Polynomial.coeff_coe] at this

end JonesFitting
