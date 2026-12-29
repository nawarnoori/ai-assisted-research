import JonesFitting.Main
import TauCeti.KnotTheory.Markov.Skein
import TauCeti.KnotTheory.Burau.Alexander
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The hypotheses of the main theorem can always be met

For every braid word there is a finitely generated group `H` with `H × ℤ` isomorphic to the cokernel
of `B - 1`, and the Jones polynomial has an expansion in `x = t + 1` with integer coefficients.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb Module TauCeti.KnotTheory

namespace JonesFitting

variable {n : ℕ}

/-- The map from the cokernel of `B - 1` to `ℤ` given by the row vector `(1, -1, 1, -1, …)`. -/
noncomputable def alternating (w : BraidWord (n + 1)) : colouringModule w →ₗ[ℤ] ℤ :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton ℤ _ 1 ∘ₗ
    dotProductBilin ℤ ℤ (fun k : Fin (n + 1) => (-1 : ℤ) ^ (k : ℕ))) (by
    rintro _ ⟨u, rfl⟩
    have h := geom_vecMul_burau_sub_one (-1 : ℤˣ) w.toBraid
    simp only [Units.val_neg, Units.val_one] at h
    refine LinearMap.mem_ker.2 ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply,
      dotProductBilin_apply_apply, Matrix.dotProduct_mulVec, burauInt]
    rw [h, zero_dotProduct, map_zero])

theorem alternating_mk (w : BraidWord (n + 1)) (u : Fin (n + 1) → ℤ) :
    alternating w (Submodule.Quotient.mk u) = (fun k : Fin (n + 1) => (-1 : ℤ) ^ (k : ℕ)) ⬝ᵥ u := by
  simp [alternating]

/-- The group `H` of the braid word: the kernel of `alternating`. -/
abbrev homologyModel (w : BraidWord (n + 1)) : Type := LinearMap.ker (alternating w)

/-- The cokernel of `B - 1` is the direct sum of `homologyModel w` and `ℤ`. -/
noncomputable def homologyModelEquiv (w : BraidWord (n + 1)) :
    (homologyModel w × ℤ) ≃ₗ[ℤ] colouringModule w := by
  let u : colouringModule w := Submodule.Quotient.mk (Pi.single 0 1)
  have hu : alternating w u = 1 := by rw [alternating_mk]; simp
  refine LinearEquiv.ofBijective
    ((LinearMap.ker (alternating w)).subtype.coprod (LinearMap.toSpanSingleton ℤ _ u)) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨h, z⟩ hz
    simp only [LinearMap.coprod_apply, Submodule.subtype_apply,
      LinearMap.toSpanSingleton_apply] at hz
    have h1 := congrArg (alternating w) hz
    rw [map_add, map_smul, hu, LinearMap.mem_ker.1 h.2, map_zero, zero_add, smul_eq_mul,
      mul_one] at h1
    subst h1
    rw [zero_smul, add_zero] at hz
    exact Prod.ext (Subtype.ext hz) rfl
  · intro y
    refine ⟨(⟨y - alternating w y • u, ?_⟩, alternating w y), ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
    · simp

/-! ### The expansion exists -/

section parity

variable {R : Type*} [CommRing R]

/-- The sign `(-1) ^ (number of strands + exponent sum)` of a braid. -/
noncomputable def braidSign (R : Type*) [CommRing R] (β : MarkovBraid) : R :=
  (-1) ^ (β.predStrands + 1) *
    (((-1 : Rˣ) ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid) : Rˣ) : R)

theorem braidSign_sigma_mul (c : BraidGroup (n + 1)) (i : Fin n) :
    braidSign R ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ = -braidSign R ⟨n, c⟩ := by
  simp only [braidSign, map_mul, BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_ofAdd,
    _root_.zpow_add, _root_.zpow_one, Units.val_mul, Units.val_neg, Units.val_one]
  ring

theorem braidSign_sigma_inv_mul (c : BraidGroup (n + 1)) (i : Fin n) :
    braidSign R ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ = -braidSign R ⟨n, c⟩ := by
  have h := braidSign_sigma_mul (R := R) ((BraidGroup.sigma (n := n + 1) i)⁻¹ * c) i
  rw [mul_inv_cancel_left] at h
  rw [h, neg_neg]

theorem braidSign_strandIncl (c : BraidGroup (n + 1)) :
    braidSign R ⟨n + 1, BraidGroup.strandIncl c⟩ = -braidSign R ⟨n, c⟩ := by
  simp only [braidSign, BraidGroup.exponentSum_strandIncl]
  ring

theorem braidSign_conj (b c : BraidGroup (n + 1)) :
    braidSign R ⟨n, c * b * c⁻¹⟩ = braidSign R ⟨n, b⟩ := by
  simp [braidSign]

theorem braidSign_mul_comm (b c : BraidGroup (n + 1)) :
    braidSign R ⟨n, b * c⟩ = braidSign R ⟨n, c * b⟩ := by
  simp [braidSign, add_comm]

theorem braidSign_markov {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidSign R β = braidSign R γ := by
  refine h.induction (motive := fun β γ => braidSign R β = braidSign R γ) (fun hm => ?_)
    (fun _ => rfl) (fun _ ih => ih.symm) (fun _ _ ih ih' => ih.trans ih')
  cases hm with
  | conj b c => exact braidSign_conj b c
  | stabilize b =>
    rw [braidSign_mul_comm, braidSign_sigma_mul, braidSign_strandIncl, neg_neg]
  | stabilizeInv b =>
    rw [braidSign_mul_comm, braidSign_sigma_inv_mul, braidSign_strandIncl, neg_neg]

theorem jonesDelta_of_sq_neg (a b : Rˣ) (hab : b ^ 2 = -a ^ 2) :
    jonesDelta b = -jonesDelta a := by
  rw [jonesDelta_eq_neg_sq_add_inv_sq, jonesDelta_eq_neg_sq_add_inv_sq a, hab, inv_neg]
  push_cast; ring

/-- Replacing `a` by `b` with `b ^ 2 = - a ^ 2`, that is `T` by `-T`, changes the trace of a braid
only by a sign. -/
theorem jonesTrace_sign (a b : Rˣ) (hab : b ^ 2 = -a ^ 2) (β : MarkovBraid) :
    β.jonesTrace a = braidSign R β * β.jonesTrace b := by
  have h2 : (b : R) ^ 2 = -(a : R) ^ 2 := by simpa using congrArg Units.val hab
  have h2' : ((b⁻¹ : Rˣ) : R) ^ 2 = -((a⁻¹ : Rˣ) : R) ^ 2 := by
    have : b⁻¹ ^ 2 = -a⁻¹ ^ 2 := by rw [inv_pow, hab, inv_neg, inv_pow]
    simpa using congrArg Units.val this
  have h4 : (b : R) ^ 4 = (a : R) ^ 4 := by linear_combination ((b : R) ^ 2 - (a : R) ^ 2) * h2
  have h4' : ((b⁻¹ : Rˣ) : R) ^ 4 = ((a⁻¹ : Rˣ) : R) ^ 4 := by
    linear_combination (((b⁻¹ : Rˣ) : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 2) * h2'
  have hd := jonesDelta_of_sq_neg a b hab
  have h := MarkovBraid.eq_of_skein (a ^ 4) (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) (jonesDelta a)
    (F := fun β => β.jonesTrace a) (G := fun β => braidSign R β * β.jonesTrace b)
    (fun β γ h => h.jonesTrace_eq a)
    (fun β γ h => by simp only [braidSign_markov h, h.jonesTrace_eq b])
    (fun n c i => by simpa using MarkovBraid.jonesTrace_skein a 1 c i)
    (fun n c i => by
      have hs := MarkovBraid.jonesTrace_skein b 1 c i
      simp only [one_mul] at hs
      rw [h4, h4', h2, h2'] at hs
      simp only [braidSign_sigma_mul, braidSign_sigma_inv_mul, smul_eq_mul,
        Units.val_pow_eq_pow_val, ← inv_pow]
      linear_combination (-braidSign R ⟨n, c⟩) * hs)
    (fun n b => MarkovBraid.jonesTrace_strandIncl a b)
    (fun n c => by
      simp only [MarkovBraid.jonesTrace_strandIncl b c, hd, braidSign_strandIncl, smul_eq_mul]
      ring)
    (by simp only [MarkovBraid.jonesTrace_one_strand, hd]; simp [braidSign])
  exact congrFun h β

end parity

open LaurentPolynomial

/-- The unit `T ^ 2` of the Laurent polynomials over the Gaussian integers. -/
noncomputable def tSq : (GaussianInt[T;T⁻¹])ˣ :=
  ⟨T 2, T (-2), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem tSq_zpow (m : ℤ) : ((tSq ^ m : (GaussianInt[T;T⁻¹])ˣ) : GaussianInt[T;T⁻¹]) = T (2 * m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [_root_.zpow_add_one, Units.val_mul, ih, mul_add, T_add]; rfl
  | pred m ih =>
    rw [_root_.zpow_sub_one, Units.val_mul, ih, mul_sub, sub_eq_add_neg, T_add]; rfl

theorem coeff_eval (ε : ℤˣ) (u : (GaussianInt[T;T⁻¹])ˣ)
    (hu : u = Units.map (Int.castRingHom (GaussianInt[T;T⁻¹]) : ℤ →* _) ε * tSq) (V : ℤ[T;T⁻¹])
    (k : ℤ) : (eval₂ (Int.castRingHom (GaussianInt[T;T⁻¹])) u V).coeff (2 * k) =
      ((((ε ^ k : ℤˣ) : ℤ) * V.coeff k : ℤ) : GaussianInt) := by
  have hc : ∀ z : ℤ, (Int.castRingHom (GaussianInt[T;T⁻¹])) z = C (z : GaussianInt) := by
    intro z; simp
  induction V using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    push_cast; ring
  | C_mul_T m z =>
    rw [RingHom.map_mul, eval₂_C, eval₂_T, hu, mul_zpow, ← map_zpow, Units.val_mul, tSq_zpow,
      Units.coe_map, MonoidHom.coe_ofClass, hc, hc, ← mul_assoc, ← map_mul, ← single_eq_C_mul_T,
      ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : m = k
    · subst h; simp [mul_comm]
    · rw [ite_eq_right_iff.2 (fun h' => absurd (by omega) h),
        ite_eq_right_iff.2 (fun h' => absurd h' h)]
      simp

/-- All exponents of `T = t ^ (1/2)` in the Jones polynomial of a closed braid have the same
parity. -/
theorem parity (w : BraidWord (n + 1)) : ∃ r : ℤ, ∀ k : ℤ,
    w.closure.jonesPolynomial.coeff k ≠ 0 → Even (k + r) := by
  let a : (GaussianInt[T;T⁻¹])ˣ :=
    ⟨T (-1), T 1, by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  let i : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  let b : (GaussianInt[T;T⁻¹])ˣ := Units.map (C : GaussianInt →+* _).toMonoidHom i * a
  have hi : i ^ 2 = -1 := by ext <;> decide
  have hab : b ^ 2 = -a ^ 2 := by
    rw [mul_pow, ← map_pow, hi]
    ext1; simp
  have ha : a⁻¹ ^ 2 = tSq := by
    ext1
    change (T 1 : GaussianInt[T;T⁻¹]) ^ 2 = T 2
    rw [T_pow]; norm_num
  have hb : b⁻¹ ^ 2 = -tSq := by rw [inv_pow, hab, inv_neg, ← inv_pow, ha]
  have h := jonesTrace_sign a b hab ⟨n, w.toBraid⟩
  rw [BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial,
    BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial, jonesDelta_of_sq_neg a b hab] at h
  have hne : jonesDelta a ≠ 0 := by
    intro h0
    rw [jonesDelta_eq_neg_sq_add_inv_sq, ← inv_pow, ha] at h0
    have h1 := congrArg (fun p : GaussianInt[T;T⁻¹] => p.coeff 2) (neg_eq_zero.1 h0)
    have h2 : ((a ^ 2 : (GaussianInt[T;T⁻¹])ˣ) : GaussianInt[T;T⁻¹]) = T (-2) := by
      change (T (-1) : GaussianInt[T;T⁻¹]) ^ 2 = T (-2)
      rw [T_pow]; norm_num
    simp only [h2, tSq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply] at h1
    revert h1; simp
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, braidSign (GaussianInt[T;T⁻¹]) ⟨n, w.toBraid⟩ =
      -C (((σ : ℤ)) : GaussianInt) := by
    refine ⟨-((-1) ^ (n + 1) * (-1) ^ Multiplicative.toAdd
      (ArtinGroup.exponentSum _ w.toBraid)), ?_⟩
    have e : ((-1 : (GaussianInt[T;T⁻¹])ˣ)) =
        Units.map (Int.castRingHom (GaussianInt[T;T⁻¹]) : ℤ →* _) (-1) := by ext1; simp
    simp only [braidSign]
    rw [e, ← map_zpow]
    generalize (-1 : ℤˣ) ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ w.toBraid) = τ
    simp
  have h3 : eval₂ (Int.castRingHom (GaussianInt[T;T⁻¹])) (a⁻¹ ^ 2) w.closure.jonesPolynomial =
      C ((σ : ℤ) : GaussianInt) *
        eval₂ (Int.castRingHom (GaussianInt[T;T⁻¹])) (b⁻¹ ^ 2) w.closure.jonesPolynomial := by
    refine mul_left_cancel₀ hne (h.trans ?_)
    rw [hσ]; ring
  have key : ∀ k : ℤ, w.closure.jonesPolynomial.coeff k =
      (σ : ℤ) * (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * w.closure.jonesPolynomial.coeff k := by
    intro k
    have h4 := congrArg (fun p : GaussianInt[T;T⁻¹] => p.coeff (2 * k)) h3
    simp only [← smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h4
    rw [coeff_eval 1 _ (by rw [ha]; simp), coeff_eval (-1) _ (by rw [hb]; ext1; simp)] at h4
    have h5 : ((w.closure.jonesPolynomial.coeff k : ℤ) : GaussianInt) =
        (((σ : ℤ) * (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * w.closure.jonesPolynomial.coeff k : ℤ) :
          GaussianInt) := by
      rw [mul_assoc, Int.cast_mul (σ : ℤ)]
      simpa using h4
    have h6 := congrArg Zsqrtd.re h5
    simpa only [Zsqrtd.re_intCast] using h6
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨0, fun k hk => ?_⟩
    rw [add_zero]
    by_contra hodd
    have h7 := key k
    rw [(Int.not_even_iff_odd.1 hodd).neg_one_zpow] at h7
    push_cast at h7; omega
  · refine ⟨1, fun k hk => ?_⟩
    by_contra hodd
    have h7 := key k
    have hev : Even k := by
      rcases Int.even_or_odd k with h8 | h8
      · exact h8
      · exact absurd (h8.add_odd odd_one) hodd
    rw [hev.neg_one_zpow] at h7
    push_cast at h7; omega

/-- **Equation (1) of the paper**: the Jones polynomial of every closed braid has an expansion in
`x = t + 1` with integer coefficients, up to a power of `T = t ^ (1/2)`. -/
theorem exists_isExpansion (w : BraidWord (n + 1)) :
    ∃ (m : ℤ) (c : Polynomial ℤ), IsExpansion w.closure.jonesPolynomial m c := by
  obtain ⟨r, hr⟩ := parity w
  obtain ⟨N, f, hf⟩ := w.closure.jonesPolynomial.exists_T_pow
  have hcoeff : ∀ k : ℕ, f.coeff k = w.closure.jonesPolynomial.coeff ((k : ℤ) - N) := by
    intro k
    have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (k : ℤ)) hf
    have h2 : (Polynomial.toLaurent f).coeff (k : ℤ) = f.coeff k := by
      rw [coeff_toLaurent]
      exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ k
    have h3 : (w.closure.jonesPolynomial * T (N : ℤ)).coeff (k : ℤ) =
        w.closure.jonesPolynomial.coeff ((k : ℤ) - N) := by
      rw [T, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul ((k : ℤ) - N)
        (fun m _ => by omega), mul_one]
    exact h2.symm.trans (h1.trans h3)
  have hpar : ∀ k : ℕ, f.coeff k ≠ 0 → Even ((k : ℤ) - N + r) := fun k hk =>
    hr _ (by rwa [← hcoeff])
  -- a polynomial in `T ^ 2` is a polynomial in `x`
  have hexp : ∀ g : Polynomial ℤ, Polynomial.toLaurent (Polynomial.expand ℤ 2 g) =
      (g.comp (Polynomial.X - 1)).eval₂ C (T 2 + 1) := by
    intro g
    have e1 : (Polynomial.eval₂ C (T 2 + 1) (Polynomial.X - 1 : Polynomial ℤ) : ℤ[T;T⁻¹]) =
        T 2 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]; ring
    rw [Polynomial.eval₂_comp, e1]
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval₂_add]
    | monomial i z =>
      rw [Polynomial.expand_monomial, Polynomial.eval₂_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, T_pow]
      congr 2
  have hV : w.closure.jonesPolynomial = Polynomial.toLaurent f * T (-N) := by
    rw [hf, mul_assoc, ← T_add]; simp
  by_cases hN : Even ((N : ℤ) + r)
  · refine ⟨-N, (Polynomial.contract 2 f).comp (Polynomial.X - 1), ?_⟩
    have hfe : f = Polynomial.expand ℤ 2 (Polynomial.contract 2 f) := by
      ext k
      rw [Polynomial.coeff_expand (by norm_num), Polynomial.coeff_contract (by norm_num)]
      split_ifs with h
      · rw [Nat.div_mul_cancel h]
      · by_contra hk
        obtain ⟨u, hu⟩ := hpar k hk
        obtain ⟨v, hv⟩ := hN
        omega
    rw [IsExpansion, ← hexp, ← hfe, hV, mul_comm]
  · refine ⟨1 - N, (Polynomial.contract 2 f.divX).comp (Polynomial.X - 1), ?_⟩
    obtain ⟨v, hv⟩ := Int.not_even_iff_odd.1 hN
    have hfe : f = Polynomial.X * Polynomial.expand ℤ 2 (Polynomial.contract 2 f.divX) := by
      ext k
      cases k with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero]
        by_contra hk
        obtain ⟨u, hu⟩ := hpar 0 hk
        omega
      | succ k =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_expand (by norm_num),
          Polynomial.coeff_contract (by norm_num), Polynomial.coeff_divX]
        split_ifs with h
        · rw [Nat.div_mul_cancel h]
        · by_contra hk
          obtain ⟨u, hu⟩ := hpar (k + 1) hk
          push_cast at hu
          omega
    have h5 : Polynomial.toLaurent f = T 1 *
        Polynomial.toLaurent (Polynomial.expand ℤ 2 (Polynomial.contract 2 f.divX)) := by
      conv_lhs => rw [hfe]
      rw [map_mul, Polynomial.toLaurent_X]
    rw [IsExpansion, ← hexp, hV, h5, sub_eq_add_neg, T_add]; ring

end JonesFitting
