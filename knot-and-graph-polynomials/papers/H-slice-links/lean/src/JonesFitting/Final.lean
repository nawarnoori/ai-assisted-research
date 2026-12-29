import JonesFitting.PrimeThree

/-!
# The final statements for the prime `3`

`d` is the dimension of `H ⊗ 𝔽₃`, where `H ⊕ ℤ` is the cokernel of `B - 1`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory Module TensorProduct

namespace JonesFitting

variable {n : ℕ}

/-- The dimension of the cokernel of `B - 1` modulo `3` is the dimension of the fixed space. -/
theorem finrank_colouring (w : BraidWord (n + 1)) :
    finrank (ZMod 3) (ZMod 3 ⊗[ℤ] colouringModule w) = fx w.toBraid := by
  let f := (burauInt w - 1).mulVecLin
  let g := Submodule.mkQ (LinearMap.range f)
  have hex : Function.Exact f g := LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ])
  have hg : Function.Surjective g := Submodule.mkQ_surjective _
  have hex' : Function.Exact (f.baseChange (ZMod 3)) (g.baseChange (ZMod 3)) :=
    lTensor_exact (ZMod 3) hex hg
  have hg' : Function.Surjective (g.baseChange (ZMod 3)) := LinearMap.lTensor_surjective _ hg
  let E := TensorProduct.piScalarRight ℤ (ZMod 3) (ZMod 3) (Fin (n + 1))
  have hE : ∀ z, E (f.baseChange (ZMod 3) z) = (b3 w.toBraid - 1).mulVecLin (E z) := by
    intro z
    have : E.toLinearMap ∘ₗ f.baseChange (ZMod 3) =
        (b3 w.toBraid - 1).mulVecLin ∘ₗ E.toLinearMap := by
      refine TensorProduct.AlgebraTensorModule.curry_injective ?_
      ext j i
      have hb : b3 w.toBraid = (burauInt w).map (Int.castRingHom (ZMod 3)) := rfl
      simp [E, f, hb, Matrix.sub_mulVec, Matrix.one_apply, Pi.single_apply, eq_comm, Matrix.mulVec,
        dotProduct]
    exact LinearMap.congr_fun this z
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.baseChange (ZMod 3))
  have h2 := LinearMap.finrank_range_add_finrank_ker (g.baseChange (ZMod 3))
  rw [LinearMap.range_eq_top.2 hg', finrank_top, LinearMap.exact_iff.1 hex'] at h2
  have h3 : LinearMap.ker (b3 w.toBraid - 1).mulVecLin =
      (LinearMap.ker (f.baseChange (ZMod 3))).map E.toLinearMap := by
    ext y
    constructor
    · intro hy
      refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
      refine LinearMap.mem_ker.2 (E.injective ?_)
      rw [hE, E.apply_symm_apply, map_zero]; exact hy
    · rintro ⟨z, hz, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      have := hE z
      rw [LinearMap.mem_ker.1 hz, map_zero] at this
      exact this.symm
  have h4 : fx w.toBraid = finrank (ZMod 3) (LinearMap.ker (f.baseChange (ZMod 3))) := by
    rw [fx, h3]; exact LinearEquiv.finrank_map_eq E _
  have h5 : finrank (ZMod 3) (ZMod 3 ⊗[ℤ] colouringModule w) =
      finrank (ZMod 3) (ZMod 3 ⊗[ℤ] ((Fin (n + 1) → ℤ) ⧸ LinearMap.range f)) := rfl
  rw [h5, h4]
  omega

section

variable (H : Type*) [AddCommGroup H] [Module.Finite ℤ H]

/-- The number `d` of the link: the dimension of `H ⊗ 𝔽₃`. -/
noncomputable abbrev d3 : ℕ := finrank (ZMod 3) (ZMod 3 ⊗[ℤ] H)

theorem fx_eq (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) :
    fx w.toBraid = d3 H + 1 := by
  rw [← finrank_colouring, ← (LinearEquiv.baseChange ℤ (ZMod 3) _ _ e).finrank_eq,
    (TensorProduct.prodRight ℤ (ZMod 3) (ZMod 3) H ℤ).finrank_eq, finrank_prod,
    (TensorProduct.AlgebraTensorModule.rid ℤ (ZMod 3) (ZMod 3)).finrank_eq, finrank_self]

/-- **The lower bounds of Theorem 1.7 for closed braids**, all cases in one formula:
`3 ^ e(d, j)` divides `c_j`. -/
theorem three_pow_ee_dvd_coeff (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w)
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) (j : ℕ) :
    (3 : ℤ) ^ ee (d3 H) j ∣ c.coeff j :=
  three_pow_dvd_of_fx w _ (fx_eq H w e) m c hV j

/-- `3 ^ d` divides `c_0`. -/
theorem three_pow_dvd_coeff_zero (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w)
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    (3 : ℤ) ^ d3 H ∣ c.coeff 0 := by
  simpa [ee] using three_pow_ee_dvd_coeff H w e m c hV 0

/-- `3 ^ (d - 2 j + 1)` divides `c_j` for `1 ≤ j ≤ d / 2`. -/
theorem three_pow_dvd_coeff (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w)
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : 2 * j ≤ d3 H) : (3 : ℤ) ^ (d3 H - 2 * j + 1) ∣ c.coeff j := by
  refine (pow_dvd_pow _ ?_).trans (three_pow_ee_dvd_coeff H w e m c hV j)
  unfold ee ff; split_ifs <;> omega

/-- `3` divides `c_j` for `1 ≤ j < f(d)`, in particular for `d / 2 < j < f(d)`. -/
theorem three_dvd_coeff_of_lt (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w)
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) (j : ℕ)
    (h2 : j < min (d3 H) ((d3 H + 1) / 2 + 2)) : (3 : ℤ) ∣ c.coeff j := by
  refine (dvd_pow_self (3 : ℤ) ?_).trans (three_pow_ee_dvd_coeff H w e m c hV j)
  unfold ee ff; split_ifs <;> omega

/-- `3 ^ (d - 1)` divides `c_1`. -/
theorem three_pow_dvd_coeff_one (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w)
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    (3 : ℤ) ^ (d3 H - 1) ∣ c.coeff 1 := by
  refine (pow_dvd_pow _ ?_).trans (three_pow_ee_dvd_coeff H w e m c hV 1)
  unfold ee ff; split_ifs <;> omega

/-- **The theorem of Lickorish and Millett for closed braids**, absolute value: at
`t^(1/2) = e^{iπ/6}` the Jones polynomial has `|V|² = 3 ^ d`. -/
theorem lickorish_millett (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (aSix⁻¹ ^ 2) w.closure.jonesPolynomial‖ ^ 2 =
      3 ^ d3 H := by
  have h := normSq_jones special_aSix n w
  rw [card_fix, fx_eq H w e, Nat.cast_pow, Nat.cast_ofNat, pow_succ (3 : ℝ) _] at h
  linarith

end

theorem aSix_sq : ((aSix⁻¹ ^ 2 : ℂˣ) : ℂ) = Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) := by
  rw [Units.val_pow_eq_pow_val, aSix_inv, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- The ideal `J_m` of the paper: it is generated by `3 ^ i x ^ j` with `2 i + j ≥ m`, in the ring of
Laurent polynomials in `T = t^(1/2)`, with `x = T² + 1`. -/
noncomputable def JJ (m : ℕ) : Ideal (LaurentPolynomial ℤ) :=
  Ideal.span {z | ∃ i j : ℕ, m ≤ 2 * i + j ∧ z = 3 ^ i * (LaurentPolynomial.T 2 + 1) ^ j}

/-- **Theorem 1.6 for closed braids**: `V ∈ J_{f(d)}` with `f(d) = min (d, ⌈d / 2⌉ + 2)`. -/
theorem jones_mem_JJ (H : Type*) [AddCommGroup H] [Module.Finite ℤ H] (w : BraidWord (n + 1))
    (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) :
    w.closure.jonesPolynomial ∈ JJ (min (d3 H) ((d3 H + 1) / 2 + 2)) := by
  obtain ⟨m, c, hV⟩ := exists_isExpansion w
  have h := three_pow_ee_dvd_coeff H w e m c hV
  rw [hV]
  refine Ideal.mul_mem_left _ _ ?_
  rw [Polynomial.eval₂_eq_sum_range]
  refine Ideal.sum_mem _ fun j _ => ?_
  obtain ⟨y, hy⟩ := h j
  rw [hy, map_mul, map_pow, mul_right_comm, mul_comm]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ee (d3 H) j, j, ?_, ?_⟩)
  · unfold ee ff; split_ifs <;> omega
  · rw [map_ofNat]

/-- **Theorem 1.6 and the lower bounds of Theorem 1.7 for every closed braid**, with nothing
assumed: `H` is the explicit group `homologyModel w`. -/
theorem prime_three_theorem (w : BraidWord (n + 1)) :
    w.closure.jonesPolynomial ∈
      JJ (min (d3 (homologyModel w)) ((d3 (homologyModel w) + 1) / 2 + 2)) ∧
    (∃ m c, IsExpansion w.closure.jonesPolynomial m c) ∧
    ∀ m c, IsExpansion w.closure.jonesPolynomial m c →
      (3 : ℤ) ^ d3 (homologyModel w) ∣ c.coeff 0 ∧
      (∀ j, 1 ≤ j → 2 * j ≤ d3 (homologyModel w) →
        (3 : ℤ) ^ (d3 (homologyModel w) - 2 * j + 1) ∣ c.coeff j) ∧
      (∀ j, j < min (d3 (homologyModel w)) ((d3 (homologyModel w) + 1) / 2 + 2) →
        (3 : ℤ) ∣ c.coeff j) :=
  ⟨jones_mem_JJ _ w (homologyModelEquiv w), exists_isExpansion w, fun m c hV =>
    ⟨three_pow_dvd_coeff_zero _ w (homologyModelEquiv w) m c hV,
      three_pow_dvd_coeff _ w (homologyModelEquiv w) m c hV,
      three_dvd_coeff_of_lt _ w (homologyModelEquiv w) m c hV⟩⟩

end JonesFitting

open JonesFitting
#print axioms prime_three_theorem
