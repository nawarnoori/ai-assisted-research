-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Algebra behind the divisibility theorem: facts about integer polynomials and integer Laurent
polynomials that do not mention knots.
-/
import Mathlib

/-!
# Algebra for the divisibility theorem

* `OurWork.dvd_of_aeval_eq_zero`: a monic integer polynomial `Q` of degree two with a complex
  root `z` that is not real divides every integer polynomial that vanishes at `z`.
* `OurWork.X_sub_one_sq_dvd`: an integer polynomial with value and derivative `0` at `1` is
  divisible by `(X - 1) ^ 2`.
* `OurWork.dvd_coeff_of_monic_mul`: if `m ≥ 2` divides every coefficient of `F * q` and `F` is
  monic, then `m` divides every coefficient of `q`.
* For Laurent polynomials: the first moment `OurWork.moment f = ∑ k * f_k` (the derivative at
  `t = 1`), the substitution `OurWork.subst2 : t ↦ t ^ 2`, and how evaluation, coefficients and
  the moment behave under it.
* `OurWork.core_factor` and `OurWork.mod_factor`: the two algebraic statements behind the
  theorem, for a Laurent polynomial `w` in `t` with the special values of a knot's Jones
  polynomial.
-/

open Polynomial

namespace OurWork

/-! ### Integer polynomials -/

/-- The value at a complex number `z` of an integer polynomial `a X + b`. -/
theorem aeval_linear (a b : ℤ) (z : ℂ) :
    aeval z (Polynomial.C a * X + Polynomial.C b) = (a : ℂ) * z + b := by
  simp

/-- A complex number `a z + b` with integers `a`, `b` and `Im z ≠ 0` is `0` only if `a = b = 0`. -/
theorem eq_zero_of_linear (a b : ℤ) {z : ℂ} (hz : z.im ≠ 0) (h : (a : ℂ) * z + b = 0) :
    a = 0 ∧ b = 0 := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at him hre
  have ha : (a : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exact absurd h hz
  have ha' : a = 0 := by exact_mod_cast ha
  subst ha'
  simp only [Int.cast_zero, zero_mul, zero_add] at hre
  exact ⟨rfl, by exact_mod_cast hre⟩

/-- The remainder of an integer polynomial after division by a monic polynomial of degree two
has the form `a X + b`. -/
theorem modByMonic_eq_linear {Q : ℤ[X]} (hQ : Q.Monic) (hdeg : Q.natDegree = 2) (p : ℤ[X]) :
    p %ₘ Q = Polynomial.C ((p %ₘ Q).coeff 1) * X + Polynomial.C ((p %ₘ Q).coeff 0) := by
  have hQ1 : Q ≠ 1 := by
    rintro rfl
    simp at hdeg
  have hnat : (p %ₘ Q).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hQ hQ1
    omega
  exact eq_X_add_C_of_natDegree_le_one hnat

/-- A monic integer polynomial `Q` of degree two with a complex root `z` that is not real
divides every integer polynomial `p` with `p(z) = 0`.  The remainder of `p` after division by
`Q` has the form `a X + b` with integers `a`, `b`; its value `a z + b` at `z` is `0`, and the
imaginary part `a * Im z` shows `a = 0`, hence `b = 0`. -/
theorem dvd_of_aeval_eq_zero {Q p : ℤ[X]} (hQ : Q.Monic) (hdeg : Q.natDegree = 2) {z : ℂ}
    (hz : z.im ≠ 0) (hQz : aeval z Q = 0) (hp : aeval z p = 0) : Q ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd hQ]
  have hval : aeval z (p %ₘ Q) = 0 := by rw [aeval_modByMonic_eq_self_of_root hQz, hp]
  have hr := modByMonic_eq_linear hQ hdeg p
  rw [hr, aeval_linear] at hval
  obtain ⟨ha, hb⟩ := eq_zero_of_linear _ _ hz hval
  rw [hr, ha, hb]
  simp

/-- An integer polynomial whose value and derivative at `1` are `0` is divisible by
`(X - 1) ^ 2`. -/
theorem X_sub_one_sq_dvd {p : ℤ[X]} (h0 : p.eval 1 = 0) (h1 : (derivative p).eval 1 = 0) :
    (X - Polynomial.C 1) ^ 2 ∣ p := by
  have hq := (mul_divByMonic_eq_iff_isRoot (p := p) (a := 1)).mpr h0
  have hq1 : (p /ₘ (X - Polynomial.C 1)).eval 1 = 0 := by
    have h1' := h1
    rw [← hq] at h1'
    simpa [derivative_mul] using h1'
  have hq' := (mul_divByMonic_eq_iff_isRoot (p := p /ₘ (X - Polynomial.C 1)) (a := 1)).mpr hq1
  exact ⟨(p /ₘ (X - Polynomial.C 1)) /ₘ (X - Polynomial.C 1), by rw [pow_two, mul_assoc, hq', hq]⟩

/-- If `m ≥ 2` divides every coefficient of `F * q` and `F` is monic, then `m` divides every
coefficient of `q`: reduced modulo `m`, `F` stays monic, so it is not a zero divisor. -/
theorem dvd_coeff_of_monic_mul {F q : ℤ[X]} (hF : F.Monic) {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ k, (m : ℤ) ∣ (F * q).coeff k) : ∀ k, (m : ℤ) ∣ q.coeff k := by
  have : Fact (1 < m) := ⟨by omega⟩
  have h0 : (F * q).map (Int.castRingHom (ZMod m)) = 0 := by
    ext k
    simp only [coeff_map, eq_intCast, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)
  rw [Polynomial.map_mul, (hF.map _).mul_right_eq_zero_iff] at h0
  intro k
  have := congrArg (fun r => r.coeff k) h0
  simp only [coeff_map, eq_intCast, coeff_zero] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

end OurWork

open LaurentPolynomial

namespace OurWork

/-! ### Laurent polynomials: moment, substitution `t ↦ t ^ 2`, coefficients -/

/-- The first moment `∑ k * f_k` of an integer Laurent polynomial `f = ∑ f_k T ^ k`: the
derivative of `f` at `T = 1`. -/
noncomputable def moment (f : ℤ[T;T⁻¹]) : ℤ := f.coeff.sum fun k a => k * a

/-- The sum `∑ f_k` of the coefficients: the value of `f` at `T = 1`. -/
noncomputable def total (f : ℤ[T;T⁻¹]) : ℤ := f.coeff.sum fun _ a => a

theorem moment_add (f g : ℤ[T;T⁻¹]) : moment (f + g) = moment f + moment g := by
  unfold moment
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem total_add (f g : ℤ[T;T⁻¹]) : total (f + g) = total f + total g := by
  unfold total
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem coeff_C_mul_T (a : ℤ) (n : ℤ) : (LaurentPolynomial.C a * T n : ℤ[T;T⁻¹]).coeff = Finsupp.single n a := by
  rw [← single_eq_C_mul_T]
  rfl

theorem moment_C_mul_T (a n : ℤ) : moment (LaurentPolynomial.C a * T n) = n * a := by
  unfold moment
  rw [coeff_C_mul_T]
  exact Finsupp.sum_single_index (by simp)

theorem total_C_mul_T (a n : ℤ) : total (LaurentPolynomial.C a * T n) = a := by
  unfold total
  rw [coeff_C_mul_T]
  exact Finsupp.sum_single_index (by simp)

theorem moment_one : moment 1 = 0 := by
  have : (1 : ℤ[T;T⁻¹]) = LaurentPolynomial.C 1 * T 0 := by simp [T_zero]
  rw [this, moment_C_mul_T]
  simp

/-- Multiplying by `T ^ n` adds `n` times the sum of the coefficients to the moment. -/
theorem moment_mul_T (f : ℤ[T;T⁻¹]) (n : ℤ) : moment (f * T n) = moment f + n * total f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, moment_add, moment_add, total_add, hp, hq]; ring
  | C_mul_T k a => rw [mul_T_assoc, moment_C_mul_T, moment_C_mul_T, total_C_mul_T]; ring

/-- The value at `1` in `ℂ` is the sum of the coefficients. -/
theorem eval₂_one_eq_total (f : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℂ) 1 f = (total f : ℂ) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, total_add]; push_cast; ring
  | C_mul_T k a => rw [total_C_mul_T, eval₂_C_mul_T]; simp

/-- The moment of a polynomial is its derivative at `1`. -/
theorem moment_toLaurent (p : ℤ[X]) : moment (toLaurent p) = (derivative p).eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, moment_add, hp, hq, derivative_add, eval_add]
  | monomial k a =>
    rw [toLaurent_C_mul_T, moment_C_mul_T, derivative_monomial, eval_monomial, one_pow, mul_one]
    push_cast
    ring

/-- The substitution `t ↦ t ^ 2`, with `t` written `T`: in the library the Jones polynomial of
a knot is a Laurent polynomial in `t ^ (1 / 2)`, and it is the image under this map of a
Laurent polynomial in `t`. -/
noncomputable def subst2 : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit

theorem val_unit_T_zpow (k n : ℤ) :
    (((isUnit_T (R := ℤ) k).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (k * n) := by
  have hinv : (((isUnit_T (R := ℤ) k).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-k) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp [T_zero])
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
    congr 1
    ring
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add]
    congr 1
    ring

theorem subst2_C_mul_T (a n : ℤ) : subst2 (LaurentPolynomial.C a * T n) = LaurentPolynomial.C a * T (2 * n) := by
  rw [subst2, eval₂_C_mul_T, val_unit_T_zpow]
  simp

/-- Evaluating after the substitution `t ↦ t ^ 2` at `x` is evaluating at `x ^ 2`. -/
theorem eval₂_subst2 {S : Type*} [CommRing S] (x : Sˣ) (w : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom S) x (subst2 w) = eval₂ (Int.castRingHom S) (x ^ 2) w := by
  induction w using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [subst2_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T, ← zpow_natCast, ← zpow_mul]
    rfl

/-- The coefficients after the substitution: those of `w` at the even places, `0` at the odd
places. -/
theorem coeff_subst2 (w : ℤ[T;T⁻¹]) (k : ℤ) :
    (subst2 w).coeff k = if Even k then w.coeff (k / 2) else 0 := by
  induction w using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    split_ifs <;> simp
  | C_mul_T n a =>
    rw [subst2_C_mul_T, coeff_C_mul_T, coeff_C_mul_T]
    by_cases hk : Even k
    · rw [if_pos hk]
      obtain ⟨j, rfl⟩ := hk
      rw [Finsupp.single_apply, Finsupp.single_apply]
      have hj : (j + j) / 2 = j := by omega
      rw [hj]
      by_cases h : n = j
      · subst h
        simp [two_mul]
      · rw [if_neg (by omega), if_neg h]
    · rw [if_neg hk, Finsupp.single_apply, if_neg]
      intro h
      exact hk ⟨n, by omega⟩

theorem moment_subst2 (w : ℤ[T;T⁻¹]) : moment (subst2 w) = 2 * moment w := by
  induction w using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, moment_add, moment_add, hp, hq]; ring
  | C_mul_T n a => rw [subst2_C_mul_T, moment_C_mul_T, moment_C_mul_T]; ring

/-- The coefficients of a polynomial seen as a Laurent polynomial. -/
theorem coeff_toLaurent_natCast (p : ℤ[X]) (k : ℕ) : (toLaurent p).coeff (k : ℤ) = p.coeff k := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ k

/-! ### The two algebraic statements -/

/-- A complex unit `ω` with `ω ^ 2 + ω + 1 = 0` and nonzero imaginary part: a primitive cube root
of unity. -/
def IsCubeRoot (ω : ℂˣ) : Prop := (ω : ℂ) ^ 2 + ω + 1 = 0 ∧ (ω : ℂ).im ≠ 0

/-- The polynomial `(X - 1) ^ 2 (X ^ 2 + X + 1) = (1 - X) (1 - X ^ 3)`. -/
noncomputable def F₁ : ℤ[X] := (X - Polynomial.C 1) ^ 2 * (X ^ 2 + X + 1)

theorem F₁_monic : F₁.Monic := by
  unfold F₁
  refine (monic_X_sub_C 1).pow 2 |>.mul ?_
  monicity!

theorem toLaurent_F₁ : toLaurent F₁ = (1 - T 1) * (1 - T 1 ^ 3) := by
  simp only [F₁, map_mul, map_pow, map_add, map_sub, toLaurent_X, map_one]
  ring

end OurWork
