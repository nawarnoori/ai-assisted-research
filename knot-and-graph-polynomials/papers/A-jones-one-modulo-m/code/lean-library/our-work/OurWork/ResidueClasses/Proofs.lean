-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The number of residue classes of Jones polynomials of knots modulo a prime p and f: proofs.
-/
import OurWork.ResidueClasses.Values

/-!
# Residue classes of Jones polynomials modulo `p` and `f`: proofs

Let `p` be an odd prime.  The factor `(1 - t) (1 - t ^ 3)` divides `V - 1` over the integers and
is invertible modulo `1 + t ^ 2` and modulo `1 - t + t ^ 2`, so the class of `V` modulo `p` and
`f` is determined by the two values of `V` in `F_p[t] / (1 + t ^ 2)` and
`F_p[t] / (1 - t + t ^ 2)`.  These are `(-1) ^ a` and `(-1) ^ b s ^ d` with `s = 2 t - 1`,
`s ^ 2 = -3`.  Every such pair occurs for a connected sum of right-handed trefoils, figure-eight
knots and knots `5_2`.
-/

open scoped Manifold
open Polynomial LaurentPolynomial

namespace OurWork

/-! ### Reduction modulo `p` -/

theorem red_T (p : ℕ) (n : ℤ) : red p (T n) = T n := by
  rw [red, eval₂_T]
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred i ih =>
    have hinv : (((isUnit_T (R := ZMod p) 1).unit⁻¹ : ((ZMod p)[T;T⁻¹])ˣ) : (ZMod p)[T;T⁻¹]) =
        T (-1) := Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp [T_zero])
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add]
    rfl

/-- Proof of `OurWork.coeff_red`. -/
theorem coeff_red_proved (p : ℕ) (w : ℤ[T;T⁻¹]) (j : ℤ) :
    (red p w).coeff j = ((w.coeff j : ℤ) : ZMod p) := by
  induction w using LaurentPolynomial.induction_on' with
  | add v w hv hw =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hv, hw, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Int.cast_add]
  | C_mul_T n a =>
    have h : red p (LaurentPolynomial.C a) = LaurentPolynomial.C (a : ZMod p) := by
      rw [red, LaurentPolynomial.eval₂_C]; rfl
    rw [map_mul, h, red_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-! ### The two quotient rings -/

section Rings

variable (p : ℕ) [Fact p.Prime]

/-- The polynomial `1 + t ^ 2` modulo `p`. -/
noncomputable def Q₄ : (ZMod p)[X] := X ^ 2 + 1

/-- The polynomial `1 - t + t ^ 2` modulo `p`. -/
noncomputable def Q₆ : (ZMod p)[X] := X ^ 2 - X + 1

theorem root_Q₄ : AdjoinRoot.root (Q₄ p) ^ 2 = -1 := by
  have h : AdjoinRoot.mk (Q₄ p) (X ^ 2 + 1) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  linear_combination h

theorem root_Q₆ : AdjoinRoot.root (Q₆ p) ^ 2 = AdjoinRoot.root (Q₆ p) - 1 := by
  have h : AdjoinRoot.mk (Q₆ p) (X ^ 2 - X + 1) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h
  linear_combination h

/-- The class of `t` modulo `1 + t ^ 2`, an invertible element. -/
noncomputable def u₄ : (AdjoinRoot (Q₄ p))ˣ :=
  ⟨AdjoinRoot.root (Q₄ p), -AdjoinRoot.root (Q₄ p), by linear_combination -root_Q₄ p,
    by linear_combination -root_Q₄ p⟩

/-- The class of `t` modulo `1 - t + t ^ 2`, an invertible element. -/
noncomputable def u₆ : (AdjoinRoot (Q₆ p))ˣ :=
  ⟨AdjoinRoot.root (Q₆ p), 1 - AdjoinRoot.root (Q₆ p), by linear_combination -root_Q₆ p,
    by linear_combination -root_Q₆ p⟩

/-- Reduction of a Laurent polynomial modulo `1 + t ^ 2`. -/
noncomputable def ev₄ : (ZMod p)[T;T⁻¹] →+* AdjoinRoot (Q₄ p) :=
  eval₂ (AdjoinRoot.of (Q₄ p)) (u₄ p)

/-- Reduction of a Laurent polynomial modulo `1 - t + t ^ 2`. -/
noncomputable def ev₆ : (ZMod p)[T;T⁻¹] →+* AdjoinRoot (Q₆ p) :=
  eval₂ (AdjoinRoot.of (Q₆ p)) (u₆ p)

/-- Both reductions together. -/
noncomputable def ev : (ZMod p)[T;T⁻¹] →+* AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p) :=
  (ev₄ p).prod (ev₆ p)

theorem ev₄_T : ev₄ p (T 1) = AdjoinRoot.root (Q₄ p) := by
  rw [ev₄, eval₂_T, zpow_one]; rfl

theorem ev₆_T : ev₆ p (T 1) = AdjoinRoot.root (Q₆ p) := by
  rw [ev₆, eval₂_T, zpow_one]; rfl

variable {p}

/-- A Laurent polynomial that is `0` in `F_p[t] / (Q)` is divisible by `Q`. -/
theorem dvd_of_eval₂_eq_zero {Q : (ZMod p)[X]} {u : (AdjoinRoot Q)ˣ}
    (hu : (u : AdjoinRoot Q) = AdjoinRoot.root Q) {D : (ZMod p)[T;T⁻¹]}
    (h : LaurentPolynomial.eval₂ (AdjoinRoot.of Q) u D = 0) : toLaurent Q ∣ D := by
  obtain ⟨n, q, hq⟩ := exists_T_pow D
  have h1 : AdjoinRoot.mk Q q = 0 := by
    have e := congrArg (LaurentPolynomial.eval₂ (AdjoinRoot.of Q) u) hq
    rw [eval₂_toLaurent, map_mul, h, zero_mul, hu] at e
    rw [← AdjoinRoot.aeval_eq]
    exact e
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_eq_zero.mp h1
  refine ⟨toLaurent g * T (-(n : ℤ)), ?_⟩
  have hD : D = toLaurent (Q * g) * T (-(n : ℤ)) := by
    rw [hq, mul_T_assoc]
    simp [T_zero]
  rw [hD, map_mul, mul_assoc]

/-- In `F_p[t] / (Q)` with `Q` monic of degree `2`, `1` and `t` are linearly independent. -/
theorem eq_zero_of_add_mul_root {Q : (ZMod p)[X]} (hQ : Q.Monic) (hd : Q.natDegree = 2)
    {x y : ZMod p} (h : AdjoinRoot.of Q x + AdjoinRoot.of Q y * AdjoinRoot.root Q = 0) :
    x = 0 ∧ y = 0 := by
  have h1 : AdjoinRoot.mk Q (Polynomial.C y * X + Polynomial.C x) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, add_comm]
    exact h
  have h2 : Polynomial.C y * X + Polynomial.C x = 0 := by
    by_contra hne
    exact hQ.not_dvd_of_natDegree_lt hne
      (lt_of_le_of_lt natDegree_linear_le (by omega)) (AdjoinRoot.mk_eq_zero.mp h1)
  constructor
  · simpa using congrArg (fun q => q.coeff 0) h2
  · simpa using congrArg (fun q => q.coeff 1) h2

variable (p)

theorem monic_Q₄ : (Q₄ p).Monic := by unfold Q₄; monicity!
theorem monic_Q₆ : (Q₆ p).Monic := by unfold Q₆; monicity!
theorem natDegree_Q₄ : (Q₄ p).natDegree = 2 := by unfold Q₄; compute_degree!
theorem natDegree_Q₆ : (Q₆ p).natDegree = 2 := by unfold Q₆; compute_degree!

variable {p}

/-- A Laurent polynomial that is `0` in both rings is divisible by both factors together. -/
theorem mul_dvd_of_ev_eq_zero {D : (ZMod p)[T;T⁻¹]} (h : ev p D = 0) :
    (1 + T 1 ^ 2) * (1 - T 1 + T 1 ^ 2) ∣ D := by
  have g4 : (1 + T 1 ^ 2 : (ZMod p)[T;T⁻¹]) ∣ D := by
    have := dvd_of_eval₂_eq_zero (u := u₄ p) rfl (congrArg Prod.fst h)
    simpa [Q₄, add_comm] using this
  have g6 : (1 - T 1 + T 1 ^ 2 : (ZMod p)[T;T⁻¹]) ∣ D := by
    have := dvd_of_eval₂_eq_zero (u := u₆ p) rfl (congrArg Prod.snd h)
    have hQ : toLaurent (Q₆ p) = 1 - T 1 + T 1 ^ 2 := by
      simp only [Q₆, map_add, map_sub, map_pow, toLaurent_X, map_one]
      ring
    rwa [hQ] at this
  have hT : (T 1 * T (-1) : (ZMod p)[T;T⁻¹]) = 1 := by rw [← T_add]; simp [T_zero]
  have hco : IsCoprime (1 + T 1 ^ 2 : (ZMod p)[T;T⁻¹]) (1 - T 1 + T 1 ^ 2) :=
    ⟨T (-1), -T (-1), by linear_combination hT⟩
  exact hco.mul_dvd g4 g6

/-- For an odd prime `p`, a multiple of `(1 - t) (1 - t ^ 3)` that is `0` in both rings is
divisible by `f`. -/
theorem fABF_dvd (hp2 : (2 : ZMod p) ≠ 0) {D : (ZMod p)[T;T⁻¹]}
    (h : ev p ((1 - T 1) * (1 - T 1 ^ 3) * D) = 0) :
    fABF p ∣ (1 - T 1) * (1 - T 1 ^ 3) * D := by
  have h4 : ev₄ p ((1 - T 1) * (1 - T 1 ^ 3) * D) = 0 := congrArg Prod.fst h
  have h6 : ev₆ p ((1 - T 1) * (1 - T 1 ^ 3) * D) = 0 := congrArg Prod.snd h
  simp only [map_mul, map_sub, map_one, map_pow, ev₄_T, ev₆_T] at h4 h6
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, 2 * c = 1 := ⟨2⁻¹, mul_inv_cancel₀ hp2⟩
  have hc4 : (2 : AdjoinRoot (Q₄ p)) * AdjoinRoot.of (Q₄ p) c = 1 := by
    have := congrArg (AdjoinRoot.of (Q₄ p)) hc
    rwa [map_mul, map_ofNat, map_one] at this
  have hc6 : (2 : AdjoinRoot (Q₆ p)) * AdjoinRoot.of (Q₆ p) c = 1 := by
    have := congrArg (AdjoinRoot.of (Q₆ p)) hc
    rwa [map_mul, map_ofNat, map_one] at this
  have r4 := root_Q₄ p
  have r6 := root_Q₆ p
  have d4 : ev₄ p D = 0 := by
    generalize AdjoinRoot.root (Q₄ p) = r at h4 r4
    have e : (1 - r) * (1 - r ^ 3) = 2 := by linear_combination (r ^ 2 - r - 1) * r4
    rw [e] at h4
    linear_combination AdjoinRoot.of (Q₄ p) c * h4 - ev₄ p D * hc4
  have d6 : ev₆ p D = 0 := by
    generalize AdjoinRoot.root (Q₆ p) = r at h6 r6
    have e : r * ((1 - r) * (1 - r ^ 3)) = 2 := by
      linear_combination (r ^ 3 - r - 2) * r6
    linear_combination AdjoinRoot.of (Q₆ p) c * r * h6 - ev₆ p D * hc6 -
      AdjoinRoot.of (Q₆ p) c * ev₆ p D * e
  exact mul_dvd_mul_left _ (mul_dvd_of_ev_eq_zero (Prod.ext d4 d6))

/-! ### The pairs of values -/

/-- The element `2 t - 1` of `F_p[t] / (1 - t + t ^ 2)`, a square root of `-3`. -/
noncomputable def s₆ (p : ℕ) [Fact p.Prime] : AdjoinRoot (Q₆ p) := 2 * AdjoinRoot.root (Q₆ p) - 1

theorem s₆_sq : s₆ p ^ 2 = -3 := by
  rw [s₆]
  linear_combination 4 * root_Q₆ p

/-- The values of Jones polynomials of knots in the two rings. -/
def knotPairs (p : ℕ) [Fact p.Prime] : Set (AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p)) :=
  {y | ∃ (L : Knot3) (w : ℤ[T;T⁻¹]), subst2 w = L.jonesPolynomial ∧ y = ev p (red p w)}

theorem ev_mul_mem {x y : AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p)} (hx : x ∈ knotPairs p)
    (hy : y ∈ knotPairs p) : x * y ∈ knotPairs p := by
  obtain ⟨L, v, hv, rfl⟩ := hx
  obtain ⟨M, w, hw, rfl⟩ := hy
  obtain ⟨S, hS⟩ := Knot.exists_isConnectedSum L M
  exact ⟨S, v * w, by rw [map_mul, hv, hw, jonesPolynomial_of_isConnectedSum hS], by
    rw [map_mul, map_mul]⟩

theorem one_mem_knotPairs : (1 : AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p)) ∈ knotPairs p :=
  ⟨Knot.unknot, 1, by rw [map_one, Knot.Link.JonesPolynomialSanity.jonesPolynomial_unknot], by
    rw [map_one, map_one]⟩

theorem pow_mem_knotPairs {x : AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p)} (hx : x ∈ knotPairs p)
    (n : ℕ) : x ^ n ∈ knotPairs p := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_knotPairs
  | succ n ih => rw [pow_succ]; exact ev_mul_mem ih hx

theorem ev_mk (f : (ZMod p)[T;T⁻¹]) : ev p f = (ev₄ p f, ev₆ p f) := rfl

theorem T_natCast_eq (p : ℕ) (n : ℕ) : (T (n : ℤ) : (ZMod p)[T;T⁻¹]) = T 1 ^ n := by
  rw [T_pow, mul_one]

/-- The right-handed trefoil has the values `-1` and `s`. -/
theorem trefoil_mem : ((-1, s₆ p) : AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p)) ∈ knotPairs p := by
  refine ⟨Knot.rightTrefoil, T 1 + T 3 - T 4, ?_, ?_⟩
  · rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_rightTrefoil]
    simp only [map_add, map_sub, subst2_T]
    norm_num
  · have h3 : (T 3 : (ZMod p)[T;T⁻¹]) = T 1 ^ 3 := T_natCast_eq p 3
    have h4 : (T 4 : (ZMod p)[T;T⁻¹]) = T 1 ^ 4 := T_natCast_eq p 4
    have r4 := root_Q₄ p
    have r6 := root_Q₆ p
    refine Prod.ext ?_ ?_
    · change -1 = ev₄ p (red p _)
      simp only [map_add, map_sub, red_T, h3, h4, map_pow, ev₄_T]
      generalize AdjoinRoot.root (Q₄ p) = r at r4 ⊢
      linear_combination (r ^ 2 - r - 1) * r4
    · change s₆ p = ev₆ p (red p _)
      simp only [map_add, map_sub, red_T, h3, h4, map_pow, ev₆_T, s₆]
      generalize AdjoinRoot.root (Q₆ p) = r at r6 ⊢
      linear_combination (r ^ 2 - 1) * r6

/-- The figure-eight knot has the values `-1` and `-1`. -/
theorem figureEight_mem :
    ((-1, -1) : AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p)) ∈ knotPairs p := by
  refine ⟨Knot.figureEight, T (-2) - T (-1) + 1 - T 1 + T 2, ?_, ?_⟩
  · rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_figureEight]
    simp only [map_add, map_sub, map_one, subst2_T]
    norm_num
  · have h2 : (T 2 : (ZMod p)[T;T⁻¹]) = T 1 ^ 2 := T_natCast_eq p 2
    have hm : (T (-2) : (ZMod p)[T;T⁻¹]) = T (-1) ^ 2 := by rw [T_pow]; norm_num
    have hT : (T 1 * T (-1) : (ZMod p)[T;T⁻¹]) = 1 := by rw [← T_add]; simp [T_zero]
    have i4 : ev₄ p (T (-1)) = -AdjoinRoot.root (Q₄ p) := by
      have e := congrArg (ev₄ p) hT
      rw [map_mul, ev₄_T, map_one] at e
      linear_combination -AdjoinRoot.root (Q₄ p) * e + ev₄ p (T (-1)) * root_Q₄ p
    have i6 : ev₆ p (T (-1)) = 1 - AdjoinRoot.root (Q₆ p) := by
      have e := congrArg (ev₆ p) hT
      rw [map_mul, ev₆_T, map_one] at e
      linear_combination (1 - AdjoinRoot.root (Q₆ p)) * e + ev₆ p (T (-1)) * root_Q₆ p
    have r4 := root_Q₄ p
    have r6 := root_Q₆ p
    refine Prod.ext ?_ ?_
    · change -1 = ev₄ p (red p _)
      simp only [map_add, map_sub, map_one, red_T, h2, hm, map_pow, ev₄_T, i4]
      linear_combination -2 * r4
    · change -1 = ev₆ p (red p _)
      simp only [map_add, map_sub, map_one, red_T, h2, hm, map_pow, ev₆_T, i6]
      linear_combination -2 * r6

/-- The knot `5_2` has the values `1` and `-1`. -/
theorem fiveTwo_mem : ((1, -1) : AdjoinRoot (Q₄ p) × AdjoinRoot (Q₆ p)) ∈ knotPairs p := by
  refine ⟨Knot.fiveTwoPlat, T 1 - T 2 + 2 * T 3 - T 4 + T 5 - T 6, ?_, ?_⟩
  · rw [jonesPolynomial_fiveTwo]
    simp only [map_add, map_sub, map_mul, map_ofNat, subst2_T]
    norm_num
  · have h2 : (T 2 : (ZMod p)[T;T⁻¹]) = T 1 ^ 2 := T_natCast_eq p 2
    have h3 : (T 3 : (ZMod p)[T;T⁻¹]) = T 1 ^ 3 := T_natCast_eq p 3
    have h4 : (T 4 : (ZMod p)[T;T⁻¹]) = T 1 ^ 4 := T_natCast_eq p 4
    have h5 : (T 5 : (ZMod p)[T;T⁻¹]) = T 1 ^ 5 := T_natCast_eq p 5
    have h6 : (T 6 : (ZMod p)[T;T⁻¹]) = T 1 ^ 6 := T_natCast_eq p 6
    have r4 := root_Q₄ p
    have r6 := root_Q₆ p
    refine Prod.ext ?_ ?_
    · change 1 = ev₄ p (red p _)
      simp only [map_add, map_sub, map_mul, map_ofNat, red_T, h2, h3, h4, h5, h6, map_pow, ev₄_T]
      generalize AdjoinRoot.root (Q₄ p) = r at r4 ⊢
      linear_combination (r ^ 4 - r ^ 3 - r + 1) * r4
    · change -1 = ev₆ p (red p _)
      simp only [map_add, map_sub, map_mul, map_ofNat, red_T, h2, h3, h4, h5, h6, map_pow, ev₆_T]
      generalize AdjoinRoot.root (Q₆ p) = r at r6 ⊢
      linear_combination (r ^ 4 - 2 * r - 1) * r6

/-- The values in the second ring: `± s ^ d`. -/
def signedPowers (p : ℕ) [Fact p.Prime] : Set (AdjoinRoot (Q₆ p)) :=
  {y | ∃ b d : ℕ, y = (-1) ^ b * s₆ p ^ d}

theorem neg_one_pow_even {R : Type*} [CommRing R] (n : ℕ) : ((-1 : R)) ^ (2 * n) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

/-- The pairs of values of Jones polynomials of knots are exactly the pairs `(± 1, ± s ^ d)`. -/
theorem knotPairs_eq : knotPairs p = ({1, -1} : Set (AdjoinRoot (Q₄ p))) ×ˢ signedPowers p := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨L, w, hw, hxy⟩
    obtain ⟨w', W, a, b, d, hw', -, ha, hb⟩ := knot_facts L
    obtain rfl := subst2_injective (hw.trans hw'.symm)
    have hx : x = ev₄ p (red p w) := congrArg Prod.fst hxy
    have hy : y = ev₆ p (red p w) := congrArg Prod.snd hxy
    constructor
    · obtain ⟨g, hg⟩ := ha
      have e := congrArg (fun q => ev₄ p (red p q)) hg
      simp only [map_mul, map_sub, map_add, map_one, map_pow, map_neg, red_T, ev₄_T, root_Q₄,
        add_neg_cancel, zero_mul] at e
      rw [hx, sub_eq_zero.mp e]
      rcases neg_one_pow_eq_or (AdjoinRoot (Q₄ p)) a with h | h <;> simp [h]
    · obtain ⟨g, hg⟩ := hb
      have e := congrArg (fun q => ev₆ p (red p q)) hg
      have h0 : 1 - AdjoinRoot.root (Q₆ p) + (AdjoinRoot.root (Q₆ p) - 1) = 0 := by ring
      simp only [map_mul, map_sub, map_add, map_one, map_pow, map_neg, map_ofNat, red_T, ev₆_T,
        root_Q₆, h0, zero_mul] at e
      exact ⟨b, d, by rw [hy, sub_eq_zero.mp e, s₆]⟩
  · rintro ⟨hx, b, d, hy⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, x = (-1) ^ a := by
      rcases hx with h | h
      · exact ⟨0, by rw [pow_zero]; exact h⟩
      · exact ⟨1, by rw [pow_one]; exact h⟩
    have h := ev_mul_mem (ev_mul_mem (pow_mem_knotPairs (trefoil_mem (p := p)) d)
      (pow_mem_knotPairs (figureEight_mem (p := p)) (a + d)))
      (pow_mem_knotPairs (fiveTwo_mem (p := p)) (b + a + d))
    convert h using 1
    simp only [Prod.pow_mk, Prod.mk_mul_mk, one_pow, mul_one]
    refine Prod.ext ?_ ?_
    · change x = _
      rw [ha]
      change _ = (-1) ^ d * (-1) ^ (a + d)
      rw [← pow_add, show d + (a + d) = a + 2 * d by ring, pow_add, neg_one_pow_even, mul_one]
    · change y = _
      change y = (-1) ^ b * s₆ p ^ d at hy
      change _ = s₆ p ^ d * (-1) ^ (a + d) * (-1) ^ (b + a + d)
      rw [hy, mul_assoc, ← pow_add, show a + d + (b + a + d) = b + 2 * (a + d) by ring, pow_add,
        neg_one_pow_even, mul_one, mul_comm]

/-- For an odd prime `p` the number of classes is twice the number of values `± s ^ d`. -/
theorem card_jonesClasses_eq (hp2 : (2 : ZMod p) ≠ 0) :
    Nat.card (jonesClasses p) = 2 * (signedPowers p).ncard := by
  have hker : ∀ x ∈ Ideal.span {fABF p}, ev p x = 0 := by
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have r4 := root_Q₄ p
    have r6 := root_Q₆ p
    refine Prod.ext ?_ ?_
    · change ev₄ p _ = 0
      simp only [fABF, map_mul, map_sub, map_add, map_one, map_pow, ev₄_T, r4, add_neg_cancel,
        zero_mul, mul_zero]
    · change ev₆ p _ = 0
      have h0 : 1 - AdjoinRoot.root (Q₆ p) + (AdjoinRoot.root (Q₆ p) - 1) = 0 := by ring
      simp only [fABF, map_mul, map_sub, map_add, map_one, map_pow, ev₆_T, r6, h0,
        zero_mul, mul_zero]
  let φ := Ideal.Quotient.lift (Ideal.span {fABF p}) (ev p) hker
  have himg : φ '' jonesClasses p = knotPairs p := by
    ext y
    constructor
    · rintro ⟨_, ⟨L, w, hw, rfl⟩, rfl⟩
      exact ⟨L, w, hw, Ideal.Quotient.lift_mk _ _ _⟩
    · rintro ⟨L, w, hw, rfl⟩
      exact ⟨_, ⟨L, w, hw, rfl⟩, Ideal.Quotient.lift_mk _ _ _⟩
  have hinj : Set.InjOn φ (jonesClasses p) := by
    rintro _ ⟨L, v, hv, rfl⟩ _ ⟨M, w, hw, rfl⟩ h
    have h' : ev p (red p v) = ev p (red p w) := h
    obtain ⟨v', V, -, -, -, hv', hV, -⟩ := knot_facts L
    obtain ⟨w', W, -, -, -, hw', hW, -⟩ := knot_facts M
    obtain rfl := subst2_injective (hv.trans hv'.symm)
    obtain rfl := subst2_injective (hw.trans hw'.symm)
    have hd : red p v - red p w = (1 - T 1) * (1 - T 1 ^ 3) * (red p V - red p W) := by
      rw [← map_sub, hV, hW]
      simp only [map_add, map_mul, map_sub, map_one, map_pow, red_T]
      ring
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hd]
    refine fABF_dvd hp2 ?_
    rw [← hd, map_sub, h', sub_self]
  have h1 : (1 : AdjoinRoot (Q₄ p)) ≠ -1 := by
    intro h
    have h0 : AdjoinRoot.of (Q₄ p) 2 + AdjoinRoot.of (Q₄ p) 0 * AdjoinRoot.root (Q₄ p) = 0 := by
      rw [map_ofNat, map_zero]
      linear_combination h
    exact hp2 (eq_zero_of_add_mul_root (monic_Q₄ p) (natDegree_Q₄ p) h0).1
  rw [← Nat.card_image_of_injOn hinj, himg, knotPairs_eq, Nat.card_coe_set_eq, Set.ncard_prod,
    Set.ncard_pair h1]

/-! ### Counting the values `± s ^ d` -/

/-- For an odd prime, `x + y s = 0` in `F_p[t] / (1 - t + t ^ 2)` only for `x = y = 0`. -/
theorem eq_zero_of_add_mul_s₆ (hp2 : (2 : ZMod p) ≠ 0) {x y : ZMod p}
    (h : AdjoinRoot.of (Q₆ p) x + AdjoinRoot.of (Q₆ p) y * s₆ p = 0) : x = 0 ∧ y = 0 := by
  have h0 : AdjoinRoot.of (Q₆ p) (x - y) + AdjoinRoot.of (Q₆ p) (2 * y) *
      AdjoinRoot.root (Q₆ p) = 0 := by
    rw [s₆] at h
    rw [map_sub, map_mul, map_ofNat]
    linear_combination h
  obtain ⟨h1, h2⟩ := eq_zero_of_add_mul_root (monic_Q₆ p) (natDegree_Q₆ p) h0
  have hy : y = 0 := (mul_eq_zero.mp h2).resolve_left hp2
  exact ⟨by rw [hy, sub_zero] at h1; exact h1, hy⟩

/-- The nonzero residues of the form `± (-3) ^ k` are the elements of `H`. -/
theorem mem_subgroup_iff (h3 : (3 : ZMod p) ≠ 0) (x : ZMod p) :
    (∃ h ∈ subgroupNegOneThree p, (h : ZMod p) = x) ↔ ∃ b k : ℕ, x = (-1) ^ b * (-3) ^ k := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    induction hh using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨1, 0, by rw [hy]; simp⟩
      · exact ⟨1, 1, by rw [hy]; simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul y z _ _ hy hz =>
      obtain ⟨b, k, e⟩ := hy
      obtain ⟨b', k', e'⟩ := hz
      exact ⟨b + b', k + k', by rw [Units.val_mul, e, e', pow_add, pow_add]; ring⟩
    | inv y _ hy =>
      obtain ⟨b, k, e⟩ := hy
      have hinv : y⁻¹ = y ^ (Fintype.card (ZMod p)ˣ - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ',
          Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one]
      exact ⟨b * (Fintype.card (ZMod p)ˣ - 1), k * (Fintype.card (ZMod p)ˣ - 1), by
        rw [hinv, Units.val_pow_eq_pow_val, e, mul_pow, pow_mul, pow_mul]⟩
  · rintro ⟨b, k, rfl⟩
    have h1 : (-1 : (ZMod p)ˣ) ∈ subgroupNegOneThree p :=
      Subgroup.subset_closure (Or.inl (by simp))
    have h3' : Units.mk0 (3 : ZMod p) h3 ∈ subgroupNegOneThree p :=
      Subgroup.subset_closure (Or.inr (by simp))
    refine ⟨(-1) ^ b * (-1 * Units.mk0 (3 : ZMod p) h3) ^ k,
      mul_mem (pow_mem h1 b) (pow_mem (mul_mem h1 h3') k), ?_⟩
    simp

/-- Proof of `OurWork.card_jonesClasses` (Result 14). -/
theorem card_jonesClasses_proved (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Nat.card (jonesClasses p) = 4 * Nat.card (subgroupNegOneThree p) := by
  have hne : ∀ n : ℕ, 0 < n → n < p → ((n : ℕ) : ZMod p) ≠ 0 := fun n h0 h1 h =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).mp h)) (by omega)
  have hp2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hne 2 (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hne 3 (by omega) (by omega)
  let α : (ZMod p)ˣ → AdjoinRoot (Q₆ p) := fun x => AdjoinRoot.of (Q₆ p) (x : ZMod p)
  let β : (ZMod p)ˣ → AdjoinRoot (Q₆ p) := fun x => AdjoinRoot.of (Q₆ p) (x : ZMod p) * s₆ p
  have o3 : AdjoinRoot.of (Q₆ p) 3 = 3 := map_ofNat _ 3
  have hS : signedPowers p =
      α '' (subgroupNegOneThree p : Set (ZMod p)ˣ) ∪ β '' (subgroupNegOneThree p : Set _) := by
    ext y
    constructor
    · rintro ⟨b, d, rfl⟩
      rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
      · obtain ⟨h, hh, e⟩ := (mem_subgroup_iff h3 _).mpr ⟨b, k, rfl⟩
        exact Or.inl ⟨h, hh, by simp only [α]; rw [e, pow_mul, s₆_sq]; simp [o3]⟩
      · obtain ⟨h, hh, e⟩ := (mem_subgroup_iff h3 _).mpr ⟨b, k, rfl⟩
        exact Or.inr ⟨h, hh, by simp only [β]; rw [e, pow_succ, pow_mul, s₆_sq]; simp [mul_assoc, o3]⟩
    · rintro (⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩)
      · obtain ⟨b, k, e⟩ := (mem_subgroup_iff h3 _).mp ⟨h, hh, rfl⟩
        exact ⟨b, 2 * k, by simp only [α]; rw [e, pow_mul, s₆_sq]; simp [o3]⟩
      · obtain ⟨b, k, e⟩ := (mem_subgroup_iff h3 _).mp ⟨h, hh, rfl⟩
        exact ⟨b, 2 * k + 1, by
          simp only [β]; rw [e, pow_succ, pow_mul, s₆_sq]; simp [mul_assoc, o3]⟩
  have hα : Function.Injective α := by
    intro x y h
    have h' : AdjoinRoot.of (Q₆ p) ((x : ZMod p) - y) + AdjoinRoot.of (Q₆ p) 0 * s₆ p = 0 := by
      rw [map_sub, map_zero, zero_mul, add_zero]
      exact sub_eq_zero.mpr h
    exact Units.ext (sub_eq_zero.mp (eq_zero_of_add_mul_s₆ hp2 h').1)
  have hβ : Function.Injective β := by
    intro x y h
    have h' : AdjoinRoot.of (Q₆ p) 0 + AdjoinRoot.of (Q₆ p) ((x : ZMod p) - y) * s₆ p = 0 := by
      rw [map_sub, map_zero, zero_add, sub_mul]
      exact sub_eq_zero.mpr h
    exact Units.ext (sub_eq_zero.mp (eq_zero_of_add_mul_s₆ hp2 h').2)
  have hdis : Disjoint (α '' (subgroupNegOneThree p : Set (ZMod p)ˣ))
      (β '' (subgroupNegOneThree p : Set (ZMod p)ˣ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    have h' : AdjoinRoot.of (Q₆ p) (-(x : ZMod p)) + AdjoinRoot.of (Q₆ p) (y : ZMod p) * s₆ p =
        0 := by
      rw [map_neg]
      simp only [α, β] at h
      linear_combination h
    exact y.ne_zero (eq_zero_of_add_mul_s₆ hp2 h').2
  rw [card_jonesClasses_eq hp2, hS, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hα, Set.ncard_image_of_injective _ hβ, ← Nat.card_coe_set_eq]
  change 2 * (Nat.card (subgroupNegOneThree p) + Nat.card (subgroupNegOneThree p)) = _
  ring

/-- Proof of `OurWork.card_jonesClasses_three`: modulo `3` one has `s ^ 2 = 0`, and the values are
`1, -1, s, -s, 0`. -/
theorem card_jonesClasses_three_proved : Nat.card (jonesClasses 3) = 10 := by
  have hp2 : (2 : ZMod 3) ≠ 0 := by decide
  have hz : (3 : ZMod 3) = 0 := by decide
  have hcard : ({(1, 0), (-1, 0), (0, 1), (0, -1), (0, 0)} : Finset (ZMod 3 × ZMod 3)).card = 5 :=
    by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let γ : ZMod 3 × ZMod 3 → AdjoinRoot (Q₆ 3) := fun x =>
    AdjoinRoot.of (Q₆ 3) x.1 + AdjoinRoot.of (Q₆ 3) x.2 * s₆ 3
  have hγ : Function.Injective γ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h' : AdjoinRoot.of (Q₆ 3) (a - c) + AdjoinRoot.of (Q₆ 3) (b - d) * s₆ 3 = 0 := by
      simp only [γ] at h
      rw [map_sub, map_sub]
      linear_combination h
    obtain ⟨h1, h2⟩ := eq_zero_of_add_mul_s₆ hp2 h'
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  have h3 : (3 : AdjoinRoot (Q₆ 3)) = 0 := by
    have h : AdjoinRoot.of (Q₆ 3) 3 = 0 := by
      rw [hz, map_zero]
    rwa [map_ofNat] at h
  have hs2 : s₆ 3 ^ 2 = 0 := by rw [s₆_sq, h3, neg_zero]
  have hS : signedPowers 3 =
      γ '' ((({(1, 0), (-1, 0), (0, 1), (0, -1), (0, 0)} : Finset (ZMod 3 × ZMod 3)) :
        Set (ZMod 3 × ZMod 3))) := by
    ext y
    constructor
    · rintro ⟨b, d, rfl⟩
      match d with
      | 0 =>
        rcases neg_one_pow_eq_or (AdjoinRoot (Q₆ 3)) b with h | h
        · exact ⟨(1, 0), by simp, by simp [γ, h]⟩
        · exact ⟨(-1, 0), by simp, by simp [γ, h]⟩
      | 1 =>
        rcases neg_one_pow_eq_or (AdjoinRoot (Q₆ 3)) b with h | h
        · exact ⟨(0, 1), by simp, by simp [γ, h]⟩
        · exact ⟨(0, -1), by simp, by simp [γ, h]⟩
      | d + 2 => exact ⟨(0, 0), by simp, by simp [γ, pow_add, hs2]⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 0, by simp [γ]⟩
      · exact ⟨1, 0, by simp [γ]⟩
      · exact ⟨0, 1, by simp [γ]⟩
      · exact ⟨1, 1, by simp [γ]⟩
      · exact ⟨0, 2, by simp [γ, hs2]⟩
  rw [card_jonesClasses_eq hp2, hS, Set.ncard_image_of_injective _ hγ, Set.ncard_coe_finset,
    hcard]

end Rings

end OurWork
