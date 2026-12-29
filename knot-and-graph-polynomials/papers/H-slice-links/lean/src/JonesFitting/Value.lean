import JonesFitting.Families
import TauCeti.KnotTheory.Markov.Components

/-!
# The value at `t = 1` and the exact order at `t = -1`

`μ` is the number of components of the closed braid, that is, the number of cycles of its
permutation. The Jones polynomial has the value `(-2) ^ (μ - 1)` at `t ^ (1/2) = 1`. So if it is
divisible by the Jones polynomial of the trivial link with `μ` components, the quotient `W` has
`W(1) = 1`, its value at `t = -1` is odd, and the order of vanishing at `t = -1` is exactly `μ - 1`.
-/

open TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory LaurentPolynomial

namespace JonesFitting

variable {n : ℕ}

/-- The number of components of the closure of a braid word: the number of cycles of the
permutation of its strands. -/
noncomputable def numComponents (w : BraidWord (n + 1)) : ℕ :=
  MarkovBraid.componentCount ⟨n, w.toBraid⟩

theorem componentCount_strandIncl (b : BraidGroup (n + 1)) :
    MarkovBraid.componentCount ⟨n + 1, BraidGroup.strandIncl b⟩ =
      MarkovBraid.componentCount ⟨n, b⟩ + 1 := by
  have hsplice := TauCeti.orbitCount_mul_swap_add_one
    (τ := BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b))
    (BraidGroup.permHom_strandIncl_last b) (Fin.castSucc_lt_last (Fin.last n)).ne
  have h := MarkovBraid.componentCount_stabilize b
  unfold MarkovBraid.componentCount at h ⊢
  rw [map_mul, BraidGroup.permHom_sigma_last] at h
  exact (h ▸ hsplice).symm

theorem componentCount_sigma_inv (c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovBraid.componentCount ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ := by
  unfold MarkovBraid.componentCount
  simp only [map_mul, map_inv, BraidGroup.permHom_sigma]
  rw [BraidGroup.transposition_eq_swap_castSucc_succ, Equiv.swap_inv]

theorem componentCount_one_strand (b : BraidGroup 1) :
    MarkovBraid.componentCount ⟨0, b⟩ = 1 := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b]; exact MarkovBraid.componentCount_one 0

/-- If `a ^ 4 = 1` the trace of a braid only sees the number of components of its closure. -/
theorem jonesTrace_of_pow_four {R : Type*} [CommRing R] (a : Rˣ) (ha : a ^ 4 = 1)
    (β : MarkovBraid) : β.jonesTrace a = jonesDelta a ^ β.componentCount := by
  have ha2 : a⁻¹ ^ 2 = a ^ 2 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact ha)
  have hz : ((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2 = 0 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ha2, sub_self]
  have h := MarkovBraid.eq_of_skein (a ^ 4) (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) (jonesDelta a)
    (F := fun β => β.jonesTrace a) (G := fun β => jonesDelta a ^ β.componentCount)
    (fun β γ h => h.jonesTrace_eq a)
    (fun β γ h => by simp only [h.componentCount_eq])
    (fun n c i => by simpa using MarkovBraid.jonesTrace_skein a 1 c i)
    (fun n c i => by simp only [componentCount_sigma_inv, hz, ha]; simp)
    (fun n b => MarkovBraid.jonesTrace_strandIncl a b)
    (fun n b => by simp only [componentCount_strandIncl, pow_succ', smul_eq_mul])
    (by simp only [MarkovBraid.jonesTrace_one_strand, componentCount_one_strand, pow_one])
  exact congrFun h β

theorem numComponents_pos (w : BraidWord (n + 1)) : 0 < numComponents w := by
  by_contra h
  have h0 : numComponents w = 0 := by omega
  have h1 := jonesTrace_of_pow_four (1 : ℤˣ) (by simp) ⟨n, w.toBraid⟩
  rw [BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial] at h1
  change _ = _ ^ numComponents w at h1
  rw [h0, pow_zero, jonesDelta_def] at h1
  simp only [inv_one, Units.val_one, one_pow] at h1
  omega

/-- **The classical value at `t = 1`**: at `t ^ (1/2) = 1` the Jones polynomial of a closed braid
with `μ` components is `(-2) ^ (μ - 1)`. -/
theorem jones_eval_one (w : BraidWord (n + 1)) :
    eval₂ (RingHom.id ℤ) 1 w.closure.jonesPolynomial = (-2) ^ (numComponents w - 1) := by
  have h1 := jonesTrace_of_pow_four (1 : ℤˣ) (by simp) ⟨n, w.toBraid⟩
  rw [BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial] at h1
  change _ = _ ^ numComponents w at h1
  have hd : jonesDelta (1 : ℤˣ) = -2 := by rw [jonesDelta_def]; simp
  rw [hd, ← Nat.sub_add_cancel (numComponents_pos w), pow_succ' (-2 : ℤ), inv_one, one_pow] at h1
  have h2 := mul_left_cancel₀ (show (-2 : ℤ) ≠ 0 by norm_num) h1
  rwa [show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _] at h2

/-- At `t ^ (1/2) = -1` the value is `2 ^ (μ - 1)`. -/
theorem jones_eval_neg_one (w : BraidWord (n + 1)) :
    eval₂ (RingHom.id ℤ) (-1) w.closure.jonesPolynomial = 2 ^ (numComponents w - 1) := by
  let i : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  have hi : i ^ 2 = -1 := by ext <;> decide
  have hi' : i⁻¹ ^ 2 = -1 := by ext <;> decide
  have hi4 : i ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hi]; simp
  have h1 := jonesTrace_of_pow_four i hi4 ⟨n, w.toBraid⟩
  rw [BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial] at h1
  change _ = _ ^ numComponents w at h1
  have hd : jonesDelta i = 2 := by
    rw [jonesDelta_eq_neg_sq_add_inv_sq, ← inv_pow, hi, hi']; decide
  rw [hd, ← Nat.sub_add_cancel (numComponents_pos w), pow_succ' (2 : GaussianInt), hi'] at h1
  have h2 := mul_left_cancel₀ (show (2 : GaussianInt) ≠ 0 by decide) h1
  have h3 : eval₂ (Int.castRingHom GaussianInt) (-1) w.closure.jonesPolynomial =
      ((eval₂ (RingHom.id ℤ) (-1) w.closure.jonesPolynomial : ℤ) : GaussianInt) := by
    generalize w.closure.jonesPolynomial = V
    induction V using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Int.cast_add]
    | C_mul_T m z =>
      rw [RingHom.map_mul, RingHom.map_mul, eval₂_C, eval₂_T, eval₂_C, eval₂_T, Int.cast_mul]
      rcases Int.even_or_odd m with h | h
      · rw [h.neg_one_zpow, h.neg_one_zpow]; simp
      · rw [h.neg_one_zpow, h.neg_one_zpow]; simp
  rw [h3] at h2
  have h4 := congrArg Zsqrtd.re h2
  rw [Zsqrtd.re_intCast] at h4
  rw [h4, show ((2 : GaussianInt)) = ((2 : ℤ) : GaussianInt) by norm_num, ← Int.cast_pow,
    Zsqrtd.re_intCast]

/-! ### The algebraic step of the theorem -/

/-- For a Laurent polynomial over the integers the values at `1` and `-1` have the same parity. -/
theorem even_eval_one_sub (W : ℤ[T;T⁻¹]) :
    Even (eval₂ (RingHom.id ℤ) 1 W - eval₂ (RingHom.id ℤ) (-1) W) := by
  induction W using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact hp.add hq
  | C_mul_T m z =>
    rw [RingHom.map_mul, RingHom.map_mul, eval₂_C, eval₂_T, eval₂_C, eval₂_T]
    rcases Int.even_or_odd m with h | h
    · rw [h.neg_one_zpow]; simp
    · rw [h.neg_one_zpow]; simp [← two_mul]

/-- **If `W(1) = 1` then `W(-1)` is odd**, for a Laurent polynomial `W` with integer coefficients. -/
theorem odd_eval_neg_one (W : ℤ[T;T⁻¹]) (h : eval₂ (RingHom.id ℤ) 1 W = 1) :
    Odd (eval₂ (RingHom.id ℤ) (-1) W) := by
  have h1 := even_eval_one_sub W
  rw [h] at h1
  obtain ⟨k, hk⟩ := h1
  exact ⟨-k, by omega⟩

/-- The value at `t ^ (1/2) = 1` of an expansion is the value of the polynomial `c` at `x = 2`. -/
theorem eval_two_of_isExpansion {V : ℤ[T;T⁻¹]} {m : ℤ} {c : Polynomial ℤ} (h : IsExpansion V m c) :
    c.eval 2 = eval₂ (RingHom.id ℤ) 1 V := by
  have hc : ∀ c : Polynomial ℤ, eval₂ (RingHom.id ℤ) 1 (c.eval₂ C (T 2 + 1)) = c.eval 2 := by
    intro c
    induction c using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval_add]
    | monomial k z =>
      rw [Polynomial.eval₂_monomial, RingHom.map_mul, eval₂_C, map_pow, map_add, eval₂_T, map_one,
        Polynomial.eval_monomial]
      norm_num
  rw [h, RingHom.map_mul, hc, eval₂_T]; simp

/-- The same at `t ^ (1/2) = -1`. -/
theorem eval_two_of_isExpansion' {V : ℤ[T;T⁻¹]} {m : ℤ} {c : Polynomial ℤ}
    (h : IsExpansion V m c) :
    (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) * c.eval 2 = eval₂ (RingHom.id ℤ) (-1) V := by
  have hc : ∀ c : Polynomial ℤ, eval₂ (RingHom.id ℤ) (-1) (c.eval₂ C (T 2 + 1)) = c.eval 2 := by
    intro c
    induction c using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval_add]
    | monomial k z =>
      rw [Polynomial.eval₂_monomial, RingHom.map_mul, eval₂_C, map_pow, map_add, eval₂_T, map_one,
        Polynomial.eval_monomial]
      norm_num
  rw [h, RingHom.map_mul, hc, eval₂_T]

/-- **The equality step.** If the polynomial `c` of a closed braid with `μ` components is divisible
by `x ^ (μ - 1)`, then the coefficient of `x ^ (μ - 1)` is odd. In particular it is not zero, and the
order at `t = -1` is exactly `μ - 1`. -/
theorem odd_coeff_of_X_pow_dvd (w : BraidWord (n + 1)) {m : ℤ} {c : Polynomial ℤ}
    (h : IsExpansion w.closure.jonesPolynomial m c)
    (hd : Polynomial.X ^ (numComponents w - 1) ∣ c) : Odd (c.coeff (numComponents w - 1)) := by
  obtain ⟨d, rfl⟩ := hd
  have h1 := eval_two_of_isExpansion h
  rw [jones_eval_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
  have h2 : d.eval 2 = (-1) ^ (numComponents w - 1) := by
    refine mul_left_cancel₀ (pow_ne_zero (numComponents w - 1) (two_ne_zero (α := ℤ))) ?_
    rw [h1, ← mul_pow]; norm_num
  have h5 : (Polynomial.X ^ (numComponents w - 1) * d).coeff (numComponents w - 1) = d.coeff 0 := by
    simpa using Polynomial.coeff_X_pow_mul d (numComponents w - 1) 0
  rw [h5]
  have h3 : (2 : ℤ) ∣ d.eval 2 - d.eval 0 := by simpa using d.sub_dvd_eval_sub 2 0
  rw [← Polynomial.coeff_zero_eq_eval_zero] at h3
  have h4 : Odd (d.eval 2) := by rw [h2]; exact Odd.pow (by decide)
  obtain ⟨k, hk⟩ := h3
  obtain ⟨l, hl⟩ := h4
  exact ⟨l - k, by omega⟩

theorem not_X_pow_dvd (w : BraidWord (n + 1)) {m : ℤ} {c : Polynomial ℤ}
    (h : IsExpansion w.closure.jonesPolynomial m c)
    (hd : Polynomial.X ^ (numComponents w - 1) ∣ c) : ¬ Polynomial.X ^ numComponents w ∣ c := by
  intro h1
  have h2 := odd_coeff_of_X_pow_dvd w h hd
  rw [(Polynomial.X_pow_dvd_iff.1 h1) _ (by have := numComponents_pos w; omega)] at h2
  exact absurd h2 (by decide)

/-- The Jones polynomial of the trivial link with `k + 1` components, the closure of the trivial
braid: `(-t ^ (1/2) - t ^ (-1/2)) ^ k`. -/
theorem jones_trivial_link (k : ℕ) :
    (BraidWord.closure ([] : BraidWord (k + 1))).jonesPolynomial =
      (-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ k := by
  induction k with
  | zero =>
    refine jones_eq_of_trace _ _ ?_
    rw [BraidWord.toBraid_nil, MarkovBraid.jonesTrace_one_strand, pow_zero, map_one, mul_one]
  | succ k ih =>
    have h := jones_strandIncl_word ([] : BraidWord (k + 1))
    rw [ih, ← pow_succ'] at h
    rw [← h]; rfl

/-- The substitution of `t = T ^ 2` in a Laurent polynomial in `t`. -/
noncomputable def inT : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  eval₂ C ⟨T 2, T (-2), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem inT_T (k : ℤ) : inT (T k) = T (2 * k) := by
  rw [inT, eval₂_T]
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [_root_.zpow_add_one, Units.val_mul, ih, mul_add, T_add]; rfl
  | pred m ih => rw [_root_.zpow_sub_one, Units.val_mul, ih, mul_sub, sub_eq_add_neg, T_add]; rfl

/-- **The quotient.** If `c` is divisible by `x ^ (μ - 1)`, the Jones polynomial of the closed braid
is the Jones polynomial of the trivial link with `μ` components times a Laurent polynomial `W` in
`t` with integer coefficients; `W(1) = 1` and `W(-1)` is odd. -/
theorem exists_quotient (w : BraidWord (n + 1)) {m : ℤ} {c : Polynomial ℤ}
    (h : IsExpansion w.closure.jonesPolynomial m c)
    (hd : Polynomial.X ^ (numComponents w - 1) ∣ c) :
    ∃ W : ℤ[T;T⁻¹], w.closure.jonesPolynomial =
        (BraidWord.closure ([] : BraidWord (numComponents w - 1 + 1))).jonesPolynomial * inT W ∧
      eval₂ (RingHom.id ℤ) 1 W = 1 ∧ Odd (eval₂ (RingHom.id ℤ) (-1) W) := by
  obtain ⟨d, rfl⟩ := hd
  have h1 := eval_two_of_isExpansion h
  have h1' := eval_two_of_isExpansion' h
  rw [jones_eval_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
  rw [jones_eval_neg_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1'
  set k := numComponents w - 1 with hk
  have h2 : d.eval 2 = (-1) ^ k := by
    refine mul_left_cancel₀ (pow_ne_zero k (two_ne_zero (α := ℤ))) ?_
    rw [h1, ← mul_pow]; norm_num
  -- the exponent of `T` that is left over is even
  have hev : Even (m + k) := by
    rcases Int.even_or_odd m with hm | hm
    · rw [hm.neg_one_zpow, h2] at h1'
      have h3 : ((-1 : ℤ)) ^ k = 1 := by
        refine mul_left_cancel₀ (pow_ne_zero k (two_ne_zero (α := ℤ))) ?_
        simpa using h1'
      have h4 : Even k := by
        by_contra h5
        rw [(Nat.not_even_iff_odd.1 h5).neg_one_pow] at h3; omega
      exact hm.add (by exact_mod_cast h4)
    · rw [hm.neg_one_zpow, h2] at h1'
      have h3 : -((-1 : ℤ)) ^ k = 1 := by
        refine mul_left_cancel₀ (pow_ne_zero k (two_ne_zero (α := ℤ))) ?_
        simp only [Units.val_neg, Units.val_one] at h1'
        linear_combination h1'
      have h4 : Odd k := by
        by_contra h5
        rw [(Nat.not_odd_iff_even.1 h5).neg_one_pow] at h3; omega
      exact hm.add_odd (by exact_mod_cast h4)
  obtain ⟨j, hj⟩ := hev
  have hpoly : ∀ p : Polynomial ℤ, inT (p.eval₂ C (T 1 + 1)) = p.eval₂ C (T 2 + 1) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval₂_add]
    | monomial i z =>
      rw [Polynomial.eval₂_monomial, RingHom.map_mul, map_pow, map_add, inT_T, map_one,
        Polynomial.eval₂_monomial, inT, eval₂_C]
      norm_num
  have hW : w.closure.jonesPolynomial =
      (BraidWord.closure ([] : BraidWord (k + 1))).jonesPolynomial *
        inT ((-1) ^ k * T j * d.eval₂ C (T 1 + 1)) := by
    rw [h, jones_trivial_link, RingHom.map_mul, RingHom.map_mul, hpoly, inT_T, map_pow, map_neg,
      map_one, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have e1 : (T 2 + 1 : ℤ[T;T⁻¹]) = T 1 * (T 1 + T (-1)) := by
      rw [mul_add, ← T_add, ← T_add]; norm_num
    have e2 : (T (2 * j) : ℤ[T;T⁻¹]) = T m * T 1 ^ k := by
      rw [T_pow, ← T_add]; congr 1; omega
    rw [e1, e2, mul_pow, neg_pow (T 1 + T (-1) : ℤ[T;T⁻¹])]
    have e3 : ((-1 : ℤ[T;T⁻¹]) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination (-(T m * T 1 ^ k * (T 1 + T (-1)) ^ k *
      Polynomial.eval₂ C (T 1 * (T 1 + T (-1))) d) : ℤ[T;T⁻¹]) * e3
  have hone : eval₂ (RingHom.id ℤ) 1 ((-1) ^ k * T j * d.eval₂ C (T 1 + 1) : ℤ[T;T⁻¹]) = 1 := by
    have hc : ∀ p : Polynomial ℤ, eval₂ (RingHom.id ℤ) 1 (p.eval₂ C (T 1 + 1)) = p.eval 2 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval_add]
      | monomial i z =>
        rw [Polynomial.eval₂_monomial, RingHom.map_mul, eval₂_C, map_pow, map_add, eval₂_T,
          map_one, Polynomial.eval_monomial]
        norm_num
    rw [RingHom.map_mul, RingHom.map_mul, hc, eval₂_T, h2, map_pow, map_neg, map_one]
    simp [← mul_pow]
  exact ⟨_, hW, hone, odd_eval_neg_one _ hone⟩

end JonesFitting
