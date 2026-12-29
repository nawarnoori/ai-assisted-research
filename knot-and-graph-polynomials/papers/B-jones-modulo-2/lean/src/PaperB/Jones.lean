import PaperB.Component
import PaperB.Planar
import TauCeti.KnotTheory.PDCode.Jones.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The Jones polynomials modulo 2 of the knots `K(n, β)`

The variable of `OrientedPDCode.jonesPolynomial` is `T = t ^ (1/2)`. `IsReduction q` says that the
Laurent polynomial `q` in `t` over the field with two elements is the reduction modulo 2 of the Jones
polynomial of a knot, given by a planar diagram with one component.
-/

open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb TauCeti.BraidGroup LaurentPolynomial

namespace PaperB

/-- Laurent polynomials over the field with two elements. -/
abbrev F2L := LaurentPolynomial (ZMod 2)

instance : CharP F2L 2 := charP_of_injective_ringHom (C : ZMod 2 →+* F2L).injective 2

/-- Reduce the coefficients modulo 2. -/
noncomputable def modTwo : LaurentPolynomial ℤ →+* F2L :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 2))

/-- Replace the variable by its square: `q(t)` becomes `q(T²)`. -/
noncomputable def inSquare : F2L →+* F2L := eval₂ C (isUnit_T 2).unit

/-- `q` is the reduction modulo 2 of the Jones polynomial of a knot. -/
def IsReduction (q : F2L) : Prop := ∃ (n : ℕ) (D : OrientedPDCode n),
  D.toPDCode.IsPlanar ∧ D.toPDCode.componentCount = 1 ∧ modTwo D.jonesPolynomial = inSquare q

/-- The mirror image of a knot has the Jones polynomial with `t` replaced by `t⁻¹`. -/
theorem IsReduction.invert {q : F2L} (h : IsReduction q) : IsReduction (invert q) := by
  obtain ⟨n, D, h1, h2, h3⟩ := h
  refine ⟨n, D.mirror, ?_, ?_, ?_⟩
  · rw [OrientedPDCode.mirror_toPDCode, isPlanar_mirror]; exact h1
  · rw [OrientedPDCode.mirror_toPDCode, componentCount_mirror]; exact h2
  · have e1 : ∀ p : LaurentPolynomial ℤ, modTwo (LaurentPolynomial.invert p) =
        LaurentPolynomial.invert (modTwo p) := by
      intro p
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | C_mul_T n a =>
        rw [map_mul, invert_C, invert_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T, modTwo,
          AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single,
          single_eq_C_mul_T, single_eq_C_mul_T, map_mul, invert_C, invert_T]
    have e2 : ∀ p : F2L, inSquare (LaurentPolynomial.invert p) =
        LaurentPolynomial.invert (inSquare p) := by
      intro p
      have ht : ∀ k : ℤ, inSquare (T k) = T (2 * k) := by
        intro k
        rw [inSquare, eval₂_T]
        have : ((isUnit_T (R := ZMod 2) 2).unit ^ k : F2Lˣ) = (isUnit_T (2 * k)).unit := by
          induction k using Int.induction_on with
          | zero => ext1; simp
          | succ k ih =>
            rw [zpow_add_one, ih]; ext1
            simp only [Units.val_mul, IsUnit.unit_spec, ← T_add]; congr 1
          | pred k ih =>
            rw [zpow_sub_one, ih, mul_inv_eq_iff_eq_mul]; ext1
            simp only [Units.val_mul, IsUnit.unit_spec, ← T_add]; congr 1; ring
        rw [this]; rfl
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | C_mul_T n a =>
        have hc : inSquare (C a) = C a := by rw [inSquare, eval₂_C]
        rw [map_mul, invert_C, invert_T, map_mul, map_mul, map_mul, hc, ht, ht, invert_C, invert_T]
        congr 2; ring
    rw [OrientedPDCode.jonesPolynomial_mirror, e1, e2, h3]

/-- The unit `A`. -/
noncomputable def A : F2Lˣ := (isUnit_T 1).unit

/-- Substitute `t = A⁻⁴`. -/
noncomputable def inA : F2L →+* F2L := eval₂ C (A⁻¹ ^ 4)

theorem inA_T (k : ℤ) : inA (T k) = ((A ^ (-4 * k) : F2Lˣ) : F2L) := by
  rw [inA, eval₂_T, zpow_mul, ← inv_pow_eq_zpow]
where
  inv_pow_eq_zpow : (A⁻¹ ^ 4 : F2Lˣ) = A ^ (-4 : ℤ) := by
    rw [zpow_neg, inv_pow]; rfl

/-- Two reductions agree if they agree after the substitution for `A`. -/
theorem modTwo_eq {n : ℕ} (D : OrientedPDCode n) {q : F2L}
    (h : D.normalizedKauffmanBracket A = inA q) : modTwo D.jonesPolynomial = inSquare q := by
  apply eval₂_C_inv_pow_injective (R := ZMod 2) (k := 2) (by decide)
  change eval₂ C (A⁻¹ ^ 2) _ = eval₂ C (A⁻¹ ^ 2) _
  rw [modTwo, eval₂_mapRingHom, inSquare, hom_eval₂]
  have e1 : (C : ZMod 2 →+* F2L).comp (Int.castRingHom (ZMod 2)) = Int.castRingHom F2L :=
    RingHom.ext_int _ _
  have e2 : (eval₂ (C : ZMod 2 →+* F2L) (A⁻¹ ^ 2)).comp C = C := by ext x; simp
  have e3 : Units.map ((eval₂ (C : ZMod 2 →+* F2L) (A⁻¹ ^ 2) : F2L →+* F2L) : F2L →* F2L)
      (isUnit_T 2).unit = A⁻¹ ^ 4 := by
    ext1
    change eval₂ _ _ (T 2) = _
    rw [eval₂_T]
    have : (A⁻¹ ^ 4 : F2Lˣ) = (A⁻¹ ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this]; rfl
  rw [e1, e2, e3, OrientedPDCode.eval₂_jonesPolynomial, h, inA]

/-- The exponent `j_n` of the paper. -/
def jexp (n : ℕ) : ℤ := if Even n then n - 2 else n + 1

theorem coeff_T_eq (k d : ℤ) : (T k : F2L).coeff d = if d = k then 1 else 0 := by
  rw [← mul_one (T k), coeff_T_mul, coeff_one]
  simp only [sub_eq_zero]

theorem delta_regular : IsLeftRegular (jonesDelta A : F2L) := by
  apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
  rw [delta_two]
  have e1 : ((A : F2Lˣ) : F2L) ^ 2 = T 2 := by
    change T 1 ^ 2 = _; rw [T_pow]; rfl
  have e2 : ((A⁻¹ : F2Lˣ) : F2L) = T (-1) := by
    have h : ((A : F2Lˣ) : F2L) * T (-1) = 1 := by
      change T 1 * T (-1) = _; rw [← T_add]; rfl
    rw [← mul_one ((A⁻¹ : F2Lˣ) : F2L), ← h, ← mul_assoc, Units.inv_mul, one_mul]
  rw [e1, e2, T_pow]
  intro h
  have h1 := congrArg (fun p : F2L => p.coeff 2) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_eq,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  revert h1; decide

/-- The formula of the paper for the Jones polynomial of `K(n, β)`. Here `x` is `χ(β)`. -/
noncomputable def formula (n : ℕ) (x : F2L) : F2L :=
  T (jexp n) * (1 + T 1 + T 2) * (1 + x) + T (jexp n - n) * (1 + T 1)

/-- **The Jones polynomial modulo 2 of `K(n, β)`.** Let `β` be a pure braid in `N`. Then the diagram
`K(n, β)` is planar, it has one component, and it has an orientation for which the reduced Jones
polynomial is given by the formula of the paper. -/
theorem jones_knot (n : ℕ) {w : BraidWord 4} (hN : w.toBraid ∈ N)
    (hp : w.toBraid ∈ pureSubgroup 4) {x : F2L} (hx : chi A w.toBraid = inA x) :
    ∃ D : OrientedPDCode (closureCode (knotWord n w)).1,
      D.toPDCode = (closureCode (knotWord n w)).2 ∧ D.toPDCode.IsPlanar ∧
      D.toPDCode.componentCount = 1 ∧ D.writhe = knotWrithe n ∧
      modTwo D.jonesPolynomial = inSquare (formula n x) := by
  have h2 : act2 (jonesDelta A) (jones 4 A w.toBraid) = (1 : Matrix (Fin 2) (Fin 2) F2L) := by
    let f : BraidGroup 4 →* (Matrix (Fin 2) (Fin 2) F2L)ˣ :=
      (Units.map (act2 (jonesDelta A) : TemperleyLieb F2L (jonesDelta A) 4 →* _)).comp (jones 4 A)
    have h : f w.toBraid = 1 := N_le_ker f (by
      ext1
      change act2 _ (jones 4 A (sigma 0) : TemperleyLieb F2L (jonesDelta A) 4) =
        act2 _ (jones 4 A (sigma 2) : TemperleyLieb F2L (jonesDelta A) 4)
      rw [jones_sigma, jones_sigma, jonesUnit_val, jonesUnit_val, crossing_def, crossing_def]
      simp only [map_add, map_smul, act2_e]
      rfl) hN
    exact congrArg Units.val h
  have hb := bracket_knot A delta_regular n w h2
  obtain ⟨D, h3, h4⟩ := exists_oriented (path_knot n hN hp)
  refine ⟨D, h3, h3 ▸ planar_closureCode _, ?_, h4, ?_⟩
  · rw [h3]
    apply componentCount_eq_one (length_code n w)
    let f : F2L →+* ZMod 2 := eval₂ (RingHom.id _) 1
    have hf : Units.map (f : F2L →* ZMod 2) A = 1 := by
      ext1; change eval₂ _ _ (T 1) = _; rw [eval₂_T, one_zpow]
    have h5 := map_bracket f A (closureCode (knotWord n w)).2
    rw [hf] at h5
    rw [← h5]
    change f (bracket A _) = 1
    have hd : jonesDelta (1 : (ZMod 2)ˣ) = 0 := by rw [jonesDelta_def]; decide
    rw [hb, map_add, map_mul, map_mul, map_mul, map_add, map_add, map_pow, map_pow, map_pow,
      map_delta, map_chi, map_inv_val, hf, hd, chi_one_of_pure hp]
    simp
  · apply modTwo_eq
    rw [OrientedPDCode.normalizedKauffmanBracket_def, h4, h3]
    change _ * bracket A _ = _
    rw [hb, hx]
    have hj : 4 * jexp n = 3 * knotWrithe n + n - 2 := by
      rw [jexp, knotWrithe]; split_ifs <;> ring
    have hneg : (-A ^ 3 : F2Lˣ) = A ^ (3 : ℤ) := by
      ext1; rw [Units.val_neg, CharTwo.neg_eq]; rfl
    have h0 := two_zero (R := F2L)
    let z : ℤ → F2L := fun k => ((A ^ k : F2Lˣ) : F2L)
    have hz : ∀ k l, z k * z l = z (k + l) := by
      intro k l; simp only [z]; rw [← Units.val_mul, ← zpow_add]
    have hz0 : z 0 = 1 := by simp [z]
    have a1 : ∀ k : ℕ, ((A : F2Lˣ) : F2L) ^ k = z k := by
      intro k; simp only [z]; rw [zpow_natCast, Units.val_pow_eq_pow_val]
    have a2 : ∀ k : ℕ, ((A⁻¹ : F2Lˣ) : F2L) ^ k = z (-k) := by
      intro k; simp only [z]; rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    have hT : ∀ k, inA (T k) = z (-4 * k) := inA_T
    rw [hneg, ← zpow_mul, formula]
    change z _ * _ = _
    simp only [map_add, map_mul, map_one, delta_two, a1, a2]
    have m1 := hz (3 * -knotWrithe n) (-((n + 2 : ℕ) : ℤ))
    have m2 := hz (3 * -knotWrithe n) ((3 * n : ℕ) : ℤ)
    have m3 := hz (-4 * jexp n) (-4)
    have m4 := hz (-4 * (jexp n - n)) (-2)
    rw [show 3 * -knotWrithe n + -((n + 2 : ℕ) : ℤ) = -4 * jexp n + -4 by push_cast; linarith,
      ← m3] at m1
    rw [show 3 * -knotWrithe n + ((3 * n : ℕ) : ℤ) = -4 * (jexp n - n) + -2 by
      push_cast; linarith, ← m4] at m2
    have p1 : z (-2) * z 2 = 1 := by rw [hz, ← hz0]; rfl
    have p2 : z (-2) * z (-2) = z (-4) := hz _ _
    have p3 : z (-4) * z (-4) = z (-8) := hz _ _
    have p4 : z 2 * z 2 = z 4 := hz _ _
    have p5 : z (-4) * z 4 = 1 := by rw [hz, ← hz0]; rfl
    have q1 : inA (T 1) = z (-4) := hT 1
    have q2 : inA (T 2) = z (-8) := hT 2
    rw [q1, q2, hT, hT]
    push_cast at *
    linear_combination (z 2 + z (-2)) * m2 + (1 + (z 2 + z (-2)) ^ 2) * (1 + inA x) * m1 +
      z (-4 * (jexp n - n)) * (p1 + p2) + z (-4 * jexp n) * (1 + inA x) *
        (z (-4) * p4 + 2 * z (-4) * p1 + z (-4) * p2 + p5 + p3 + z (-4) * h0)

end PaperB
