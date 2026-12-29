-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
What is known about the Jones polynomial of a knot at the roots of f, as divisibility over the
integers, and the values of four knots.
-/
import OurWork.ResidueClasses.Statements
import OurWork.Consequences.Proofs
import Canon.Lemmas.Knot.TwistKnotJones

/-!
# The values behind the count of residue classes

For every knot, `V = 1 + (1 - t) (1 - t ^ 3) W`; `1 + t ^ 2` divides `V - (-1) ^ a`; and
`1 - t + t ^ 2` divides `V - (-1) ^ b (2 t - 1) ^ d`.  The last two are the values at `i` and at
the sixth root of unity `z`, where `2 z - 1 = i √3`.
-/

open scoped Manifold
open Polynomial LaurentPolynomial

namespace OurWork

/-- The substitution `t ↦ t ^ 2` is injective. -/
theorem subst2_injective : Function.Injective subst2 := by
  intro v w h
  ext j
  have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (2 * j)) h
  simp only [coeff_subst2, if_pos (even_two_mul j)] at h'
  have hj : 2 * j / 2 = j := by omega
  rwa [hj] at h'

/-- An integer Laurent polynomial that vanishes at `i` is divisible by `1 + t ^ 2`. -/
theorem one_add_sq_dvd (f : ℤ[T;T⁻¹]) (hf : LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 Complex.I Complex.I_ne_zero) f = 0) : (1 + T 1 ^ 2) ∣ f := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  have h0 : aeval Complex.I p = 0 := by
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 Complex.I Complex.I_ne_zero)) hp
    rw [eval₂_toLaurent, map_mul, hf, zero_mul] at h
    exact h
  obtain ⟨u, hu⟩ := dvd_of_aeval_eq_zero (Q := X ^ 2 + 1) (by monicity!) (by compute_degree!)
    (z := Complex.I) (by simp) (by simp) h0
  refine ⟨toLaurent u * T (-(n : ℤ)), ?_⟩
  have h : f = toLaurent p * T (-(n : ℤ)) := by
    rw [hp, mul_T_assoc]
    simp [T_zero]
  rw [h, hu]
  simp only [map_mul, map_add, map_pow, toLaurent_X, map_one]
  ring

/-- The facts about the Jones polynomial of a knot, as divisibility over the integers. -/
theorem knot_facts (L : Knot3) : ∃ (w W : ℤ[T;T⁻¹]) (a b d : ℕ), subst2 w = L.jonesPolynomial ∧
    w = 1 + (1 - T 1) * (1 - T 1 ^ 3) * W ∧ (1 + T 1 ^ 2) ∣ w - (-1) ^ a ∧
    (1 - T 1 + T 1 ^ 2) ∣ w - (-1) ^ b * (2 * T 1 - 1) ^ d := by
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link L
  have hPs : P.IsDiagramOfSphere o L.toSphere := ⟨L, Knot.Link.IsotopicB.refl _, hP⟩
  obtain ⟨w, hw, h1, hd, ⟨ω, hω, h3⟩, hI⟩ := knot_values L.toSphere P o hPs
  obtain ⟨W, hW⟩ := core_factor w h1 hd ω hω h3
  -- the value at `i` is not `0`: compare the values at `1` modulo `2`
  have hI0 : LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 Complex.I Complex.I_ne_zero) w ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ := one_add_sq_dvd w h0
    have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (hW.symm.trans hg)
    simp only [map_add, map_mul, map_sub, map_pow, map_one, eval₂_T, one_zpow, Units.val_one,
      sub_self, zero_mul, add_zero, one_pow] at e
    omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (1 + T 1 ^ 2 : ℤ[T;T⁻¹]) ∣ w - (-1) ^ a := by
    rcases hI with h | h | h
    · exact ⟨0, one_add_sq_dvd _ (by rw [map_sub, h]; simp)⟩
    · exact ⟨1, one_add_sq_dvd _ (by rw [map_sub, h]; simp)⟩
    · exact absurd h hI0
  -- the point `z = exp (π i / 3)`
  obtain ⟨z, hz⟩ : ∃ z : ℂˣ, z =
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _)) ^ 2 := ⟨_, rfl⟩
  have hzexp : (z : ℂ) = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
    rw [hz, Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hre : (z : ℂ).re = 1 / 2 := by
    rw [hzexp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have him : (z : ℂ).im = Real.sqrt 3 / 2 := by
    rw [hzexp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have him0 : (z : ℂ).im ≠ 0 := by rw [him]; positivity
  have hs : 2 * (z : ℂ) - 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
    apply Complex.ext
    · simp [hre]
    · simp [him]
      ring
  have hzeq : (z : ℂ) ^ 2 - z + 1 = 0 := by
    have h3' : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq : (2 * (z : ℂ) - 1) ^ 2 = -3 := by
      rw [hs, mul_pow, h3', Complex.I_sq]; ring
    linear_combination (1 / 4 : ℂ) * hsq
  have h6 := LinkPoly.eval_jones_sixthRoot_proved.{0} (le_refl 1) L.toSphere P o hPs
  obtain ⟨M, _, q, hq⟩ := h6.1
  obtain ⟨ε, hε, hεV⟩ := h6.2 M q hq
  rw [Nat.sub_self, pow_zero, mul_one, ← hw, eval₂_subst2, ← hz, ← hs] at hεV
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, ε = (-1) ^ b := by
    rcases hε with h | h
    · exact ⟨0, by rw [h, pow_zero]⟩
    · exact ⟨1, by rw [h, pow_one]⟩
  obtain ⟨d, hdV⟩ : ∃ d : ℕ, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z w =
      (-1) ^ b * (2 * (z : ℂ) - 1) ^ d := ⟨_, hεV⟩
  refine ⟨w, W, a, b, d, ?_, hW, ha,
    sixthRoot_factor hzeq him0 (w - (-1) ^ b * (2 * T 1 - 1) ^ d) ?_⟩
  · rw [hw, Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones L P o hP]
  · rw [map_sub, hdV]
    simp only [map_mul, map_pow, map_sub, map_neg, map_one, map_ofNat, eval₂_T, zpow_one, sub_self]

/-! ### The knot `5_2` -/

/-- The states of the 2-bridge diagram of `[2, 3]`: their pairs (number of `B`-smoothings, number
of circles). -/
def statesTwoThree : List (ℕ × ℕ) :=
  [(0, 4), (1, 3), (1, 3), (2, 2), (1, 3), (2, 2), (2, 2), (3, 1), (1, 3), (2, 2), (2, 2), (3, 1),
    (2, 2), (3, 1), (3, 1), (4, 2), (1, 3), (2, 2), (2, 2), (3, 1), (2, 2), (3, 1), (3, 1), (4, 2),
    (2, 4), (3, 3), (3, 3), (4, 2), (3, 3), (4, 2), (4, 2), (5, 3)]

set_option maxRecDepth 100000 in
/-- The Jones polynomial of the knot `5_2` from its 2-bridge diagram of `[2, 3]`:
`t - t ^ 2 + 2 t ^ 3 - t ^ 4 + t ^ 5 - t ^ 6`. -/
theorem jones_twoBridge_two_three (o : (Diagram.twoBridge [2, 3]).Orientation) :
    LinkPoly.jones (Diagram.twoBridge [2, 3]) o =
      T 2 - T 4 + 2 * T 6 - T 8 + T 10 - T 12 := by
  have h := LinkPoly.pow_mul_jones_of_natTables (Diagram.twoBridge [2, 3])
    Knot.TwistKnotJones.arcsFive Knot.TwistKnotJones.outFive (n := 5) (p := 5) (m := 0) (C := 3)
    (L := statesTwoThree) (by decide +kernel) (by decide) o
  have hQ : ∀ x : ℤ[T;T⁻¹], (-1) ^ 5 * x ^ 5 * (statesTwoThree.map
      fun q : ℕ × ℕ => x ^ (q.1 + (3 - (q.2 - 1))) * (-x ^ 2 - 1) ^ (q.2 - 1)).sum =
      x ^ 5 - x ^ 7 + 2 * x ^ 9 - x ^ 11 + x ^ 13 - x ^ 15 := by
    intro x
    simp only [statesTwoThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  refine (IsUnit.pow (2 * 0 + 3) (isUnit_T (R := ℤ) 1)).mul_left_cancel (h.trans ?_)
  rw [hQ]
  simp only [T_pow, mul_add, mul_sub, mul_left_comm _ (2 : ℤ[T;T⁻¹]), ← T_add]
  norm_num

/-- The Jones polynomial of the knot `5_2` as a knot in `ℝ³`. -/
theorem jonesPolynomial_fiveTwo : Knot.Link.jonesPolynomial Knot.fiveTwoPlat =
    T 2 - T 4 + 2 * T 6 - T 8 + T 10 - T 12 := by
  rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones _ _ _ Knot.isDiagramOf_fiveTwoPlat]
  exact jones_twoBridge_two_three _

end OurWork
