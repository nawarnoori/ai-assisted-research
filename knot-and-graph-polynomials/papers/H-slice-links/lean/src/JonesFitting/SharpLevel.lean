import JonesFitting.Sharp

/-!
# All exponents, and Theorem 1.6 for `d ≤ 5`

The paper also allows exponents `a` for which `T ^ (-a) V` has negative powers of `t`. Its
coefficients `c_j` are then those of a power series in `x`. This file extends the bounds to them,
and shows that `f(d)` cannot be larger in Theorem 1.6 for `d ≤ 5`.
-/

open TauCeti TauCeti.KnotTheory

namespace JonesFitting

/-- `f` is the power series in `x` of `T ^ (-a) V` for some exponent `a` for which this is a Laurent
polynomial `q` in `t`. Here `c = t ^ k q` is a polynomial in `x`, and `t = x - 1`. -/
def IsSeries (V : LaurentPolynomial ℤ) (f : PowerSeries ℤ) : Prop :=
  ∃ (m : ℤ) (c : Polynomial ℤ) (k : ℕ), IsExpansion V m c ∧
    f * (PowerSeries.X - 1) ^ k = (c : PowerSeries ℤ)

theorem isUnit_X_sub_one : IsUnit (PowerSeries.X - 1 : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- **The lower bounds of Theorem 1.7 for all exponents that the paper allows.** -/
theorem three_pow_ee_dvd_series {n : ℕ} (w : BraidWord (n + 1)) {f : PowerSeries ℤ}
    (hf : IsSeries w.closure.jonesPolynomial f) (j : ℕ) :
    (3 : ℤ) ^ ee (d3 (homologyModel w)) j ∣ PowerSeries.coeff j f := by
  obtain ⟨m, c, k, hV, h⟩ := hf
  have hc : (c : PowerSeries ℤ) ∈ Kd (d3 (homologyModel w)) := mem_Kd.2 fun i => by
    rw [Polynomial.coeff_coe]
    exact three_pow_ee_dvd_coeff _ w (homologyModelEquiv w) m c hV i
  rw [← h] at hc
  exact mem_Kd.1 ((Ideal.mul_unit_mem_iff_mem _ (isUnit_X_sub_one.pow k)).1 hc) j

/-- **Theorem 1.7 for closed braids and `d ≤ 5`**, over all exponents that the paper allows. -/
theorem exact_series_of_le_five {d : ℕ} (hd : d ≤ 5) (j k : ℕ) :
    (∀ (n : ℕ) (w : BraidWord (n + 1)) (f : PowerSeries ℤ), d3 (homologyModel w) = d →
      IsSeries w.closure.jonesPolynomial f → (3 : ℤ) ^ k ∣ PowerSeries.coeff j f) ↔
      k ≤ ee d j := by
  constructor
  · intro h
    refine (exact_of_le_five hd j k).1 fun n w m c h1 h2 => ?_
    have := h n w c h1 ⟨m, c, 0, h2, by simp⟩
    rwa [Polynomial.coeff_coe] at this
  · rintro hk n w f rfl hf
    exact (pow_dvd_pow _ hk).trans (three_pow_ee_dvd_series w hf j)

/-! ### Theorem 1.6 is sharp for `d ≤ 5` -/

theorem three_eq_zero : (3 : ZMod 3) = 0 := by decide

theorem two_ne_zero_three : (1 : ZMod 3) + 1 ≠ 0 := by decide

open LaurentPolynomial in
/-- `x ^ d`, times a power of `T`, does not lie in `J_m` for `m > d`. -/
theorem X_pow_not_mem_JJ {d m : ℕ} (h : d < m) (a : ℤ) :
    T a * (T 2 + 1 : LaurentPolynomial ℤ) ^ d ∉ JJ m := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro hmem
  -- Reduce the coefficients modulo `3`.
  let uT : (LaurentPolynomial (ZMod 3))ˣ := ⟨T 1, T (-1), by rw [← T_add]; simp,
    by rw [← T_add]; simp⟩
  let r : LaurentPolynomial ℤ →+* LaurentPolynomial (ZMod 3) :=
    LaurentPolynomial.eval₂ ((LaurentPolynomial.C).comp (Int.castRingHom (ZMod 3))) uT
  have hrT : r (T 2) = T 2 := by
    change LaurentPolynomial.eval₂ _ uT (T 2) = _
    rw [LaurentPolynomial.eval₂_T, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      Units.val_pow_eq_pow_val]
    change (T 1 : LaurentPolynomial (ZMod 3)) ^ 2 = _
    rw [T_pow]; norm_num
  have h3 : (3 : LaurentPolynomial (ZMod 3)) = 0 := by
    have := congrArg (LaurentPolynomial.C (R := ZMod 3)) three_eq_zero
    rwa [map_ofNat, map_zero] at this
  set y : LaurentPolynomial (ZMod 3) := T 2 + 1 with hy
  have hle : JJ m ≤ (Ideal.span {y ^ (d + 1)}).comap r := by
    rw [JJ, Ideal.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_mul, map_pow, map_pow, map_ofNat, h3, map_add, hrT,
      map_one, ← hy]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega)))
    · rw [zero_pow (by omega), zero_mul]; exact Ideal.zero_mem _
  have h1 := hle hmem
  rw [Ideal.mem_comap, map_mul, map_pow, map_add, hrT, map_one, ← hy,
    Ideal.mem_span_singleton] at h1
  have h2 : y ^ (d + 1) ∣ y ^ d := (IsUnit.dvd_mul_left ((isUnit_T a).map r)).1 h1
  -- So `y` is a unit. But `y = T² + 1` vanishes at a square root of `-1`.
  let p : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
  have hp : p.degree = 2 := by
    have : p = Polynomial.X ^ 2 + Polynomial.C 1 := by simp [p]
    rw [this]; exact Polynomial.degree_X_pow_add_C (by norm_num) _
  haveI : Nontrivial (AdjoinRoot p) := AdjoinRoot.nontrivial p (by rw [hp]; norm_num)
  have hroot : AdjoinRoot.root p ^ 2 + 1 = 0 := by
    have := AdjoinRoot.eval₂_root p
    simpa [p] using this
  let u : (AdjoinRoot p)ˣ := ⟨AdjoinRoot.root p, -AdjoinRoot.root p,
    by linear_combination -hroot, by linear_combination -hroot⟩
  have hy0 : LaurentPolynomial.eval₂ (AdjoinRoot.of p) u y = 0 := by
    rw [hy, map_add, map_one, LaurentPolynomial.eval₂_T]
    have : ((u ^ (2 : ℤ) : (AdjoinRoot p)ˣ) : AdjoinRoot p) = AdjoinRoot.root p ^ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [this, hroot]
  have hyne : y ≠ 0 := by
    intro h0
    have h4 := congrArg (LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) 1) h0
    rw [hy, map_add, map_one, LaurentPolynomial.eval₂_T, map_zero, one_zpow, Units.val_one] at h4
    exact two_ne_zero_three h4
  obtain ⟨g, hg⟩ := h2
  have h5 : y * g = 1 := by
    refine mul_left_cancel₀ (pow_ne_zero d hyne) ?_
    rw [mul_one, ← mul_assoc, ← pow_succ]; exact hg.symm
  have h6 := congrArg (LaurentPolynomial.eval₂ (AdjoinRoot.of p) u) h5
  rw [map_mul, hy0, zero_mul, map_one] at h6
  exact zero_ne_one h6

/-- The trivial link with `d + 1` components has the given `d` and does not lie in `J_{d+1}`. -/
theorem level_trivial (d : ℕ) : ∃ w : BraidWord (d + 1), d3 (homologyModel w) = d ∧
    ∀ m, d < m → w.closure.jonesPolynomial ∉ JJ m := by
  have h := realises_unknot.trivials d
  rw [zero_add, mul_one] at h
  obtain ⟨w, a, h1, h2⟩ := h
  refine ⟨w, d3_of_b3 w h1, fun m hm hmem => X_pow_not_mem_JJ hm a ?_⟩
  rw [h2, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X, neg_pow] at hmem
  have h3 := Ideal.mul_mem_left _ ((-1) ^ d) hmem
  have h4 : ((-1 : LaurentPolynomial ℤ) ^ d) * (-1) ^ d = 1 := by
    rw [← mul_pow]; simp
  convert h3 using 1
  linear_combination (-(LaurentPolynomial.T a * (LaurentPolynomial.T 2 + 1) ^ d)) * h4

/-- **Theorem 1.6 for closed braids and `d ≤ 5`**: `V ∈ J_m` for all closed braids with this `d` if
and only if `m ≤ f(d)`. -/
theorem level_of_le_five {d : ℕ} (hd : d ≤ 5) (m : ℕ) :
    (∀ (n : ℕ) (w : BraidWord (n + 1)), d3 (homologyModel w) = d →
      w.closure.jonesPolynomial ∈ JJ m) ↔ m ≤ min d ((d + 1) / 2 + 2) := by
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := level_trivial d
    by_contra hm
    exact h2 m (by omega) (h d w h1)
  · rintro hm n w rfl
    refine (Ideal.span_mono ?_ : JJ _ ≤ JJ m)
      (jones_mem_JJ (homologyModel w) w (homologyModelEquiv w))
    rintro _ ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hm.trans hij, rfl⟩

end JonesFitting
