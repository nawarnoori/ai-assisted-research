import JonesFitting.Exists

/-!
# Sanity tests on small braids

The definitions are compared with known Jones polynomials for the closures of `σ_1 ^ 2` (Hopf link),
`σ_1 ^ 3` (trefoil) and `(σ_1 σ_2 σ_3) ^ 4` (the torus link `T(4,4)`). The `theorem`s are proved.
The `#eval` lines are only computer calculations and nothing depends on them.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb Module TauCeti.KnotTheory LaurentPolynomial

namespace JonesFitting

variable {n : ℕ}

/-- The braid word `σ_1 ^ k` on two strands. -/
def twoStrand (k : ℕ) : BraidWord (1 + 1) := List.replicate k (0, 1)

/-- The braid word `(σ_1 σ_2 σ_3) ^ 4`, with closure `T(4,4)`. -/
def torus44 : BraidWord (3 + 1) :=
  let d : BraidWord (3 + 1) := [(0, 1), (1, 1), (2, 1)]
  (d ++ d) ++ (d ++ d)

/-! ### Jones polynomials computed by running the definitions -/

/-- Number of cycles of a permutation, by following each one. -/
def cycles {N : ℕ} (f : Fin N → Fin N) : ℕ := Id.run do
  let tab := Array.ofFn fun i => (f i).val
  let mut seen := Array.replicate N false
  let mut c := 0
  for i in [0:N] do
    if !seen[i]! then
      c := c + 1
      let mut j := i
      for _ in [0:N] do
        if seen[j]! then break
        seen := seen.set! j true
        j := tab[j]!
  return c

/-- The coefficients of `T ^ (-60), …, T ^ 60` in the state sum that defines the Jones polynomial.
Valid when every strand meets a crossing. -/
def jonesTable (w : BraidWord (n + 1)) : Array ℤ := Id.run do
  let D := w.closure
  let L := w.length
  let mut acc : Array ℤ := Array.replicate 121 0
  for code in [0:2 ^ L] do
    let s : Fin L → Bool := fun i => code.testBit i
    let loops := cycles (D.statePerm s) / 2
    let mut e : ℤ := 0
    for i in List.finRange L do
      e := e + (if D.crossingSign i = 1 then bif s i then 1 else 2 else bif s i then -2 else -1)
    let k := loops - 1
    for r in [0:k + 1] do
      let pos := (e + k - 2 * r + 60).toNat
      acc := acc.set! pos (acc[pos]! + (-1) ^ (L + k) * (k.choose r : ℤ))
  return acc

/-- The exponent `m` of the lowest term, and the numbers `c_0, c_1, …`. -/
def expansion (w : BraidWord (n + 1)) : ℤ × List ℤ := Id.run do
  let t := jonesTable w
  let lo := (t.findIdx? (· ≠ 0)).getD 0
  let g : List ℤ := (List.range 25).map fun i => (t[lo + 2 * i]?).getD 0
  let c := (List.range 25).map fun j =>
    ((List.range 25).map fun i => g[i]! * (i.choose j : ℤ) * (-1) ^ (i - j)).sum
  return ((lo : ℤ) - 60, c)

#eval expansion (twoStrand 2)
#eval expansion (twoStrand 3)
#eval expansion torus44
#eval (List.finRange 121).filterMap fun i =>
  let z := (jonesTable (twoStrand 3))[i.val]!
  if z = 0 then none else some ((i.val : ℤ) - 60, z)

/-! ### The same Jones polynomials, proved -/

section proved

/-- The unit `T` of the integer Laurent polynomials. -/
noncomputable abbrev aT : (ℤ[T;T⁻¹])ˣ := (isUnit_T (R := ℤ) 1).unit

theorem aT_inv : ((aT⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1

theorem aT_val : (aT : ℤ[T;T⁻¹]) = T 1 := (isUnit_T (R := ℤ) 1).unit_spec

theorem delta_eq : jonesDelta aT = -(T 2 + T (-2) : ℤ[T;T⁻¹]) := by
  rw [jonesDelta_def, aT_inv, aT_val, T_pow, T_pow]; norm_num

theorem delta_ne_zero : jonesDelta aT ≠ 0 := by
  rw [delta_eq]
  intro h
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) (neg_eq_zero.1 h)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply] at h1
  revert h1; simp

theorem jones_eq_of_trace (w : BraidWord (n + 1)) (V : ℤ[T;T⁻¹])
    (h : MarkovBraid.jonesTrace ⟨n, w.toBraid⟩ aT = jonesDelta aT * eval₂ C (aT⁻¹ ^ 2) V) :
    w.closure.jonesPolynomial = V := by
  refine eval₂_C_inv_pow_injective (R := ℤ) (k := 2) two_ne_zero ?_
  rw [BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial] at h
  have hC : (Int.castRingHom ℤ[T;T⁻¹]) = C := Subsingleton.elim _ _
  rw [hC] at h
  exact mul_left_cancel₀ delta_ne_zero h

theorem twoStrand_toBraid (k : ℕ) :
    (twoStrand k).toBraid = BraidGroup.sigma (n := 1 + 1) 0 ^ k := by
  induction k with
  | zero => exact BraidWord.toBraid_nil
  | succ k ih =>
    rw [twoStrand, List.replicate_succ, BraidWord.toBraid_cons, ← twoStrand, ih, pow_succ']
    simp

/-- The closure of `σ_1 ^ 3` has the Jones polynomial `t + t ^ 3 - t ^ 4` of the trefoil. -/
theorem jones_trefoil : (twoStrand 3).closure.jonesPolynomial = T 2 + T 6 - T 8 := by
  refine jones_eq_of_trace _ _ ?_
  rw [twoStrand_toBraid]
  refine (MarkovBraid.jonesTrace_sigma_pow_three aT).trans ?_
  congr 1
  simp only [map_add, map_sub, eval₂_T, zpow_ofNat, ← pow_mul, Units.val_pow_eq_pow_val]

/-- The closure of `σ_1 ^ 2` has the Jones polynomial `-t ^ (1/2) - t ^ (5/2)` of the Hopf link. -/
theorem jones_hopf : (twoStrand 2).closure.jonesPolynomial = -T 1 - T 5 := by
  refine jones_eq_of_trace _ _ ?_
  rw [twoStrand_toBraid]
  have h1 := MarkovBraid.jonesTrace_skein aT 1 (BraidGroup.sigma (n := 1 + 1) 0) (0 : Fin 1)
  have h2 : MarkovBraid.jonesTrace ⟨1, 1⟩ aT = jonesDelta aT * jonesDelta aT := by
    have := MarkovBraid.jonesTrace_strandIncl aT (1 : BraidGroup (0 + 1))
    rwa [map_one, MarkovBraid.jonesTrace_one_strand] at this
  have h3 : MarkovBraid.jonesTrace ⟨1, BraidGroup.sigma (n := 1 + 1) 0⟩ aT = jonesDelta aT := by
    have := MarkovBraid.jonesTrace_stabilize aT (1 : BraidGroup (0 + 1))
    rw [map_one, one_mul, MarkovBraid.jonesTrace_one_strand] at this
    exact this
  rw [one_mul, one_mul, inv_mul_cancel, h2, h3, ← pow_two] at h1
  have h4 : (T 4 : ℤ[T;T⁻¹]) * T (-4) = 1 := by rw [← T_add]; simp
  have p4 : (T 1 : ℤ[T;T⁻¹]) ^ 4 = T 4 := by rw [T_pow]; norm_num
  have p2 : (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; norm_num
  have q4 : (T (-1) : ℤ[T;T⁻¹]) ^ 4 = T (-4) := by rw [T_pow]; norm_num
  have q2 : (T (-1) : ℤ[T;T⁻¹]) ^ 2 = T (-2) := by rw [T_pow]; norm_num
  rw [aT_inv, aT_val, p4, p2, q4, q2, delta_eq] at h1
  have h5 : eval₂ C (aT⁻¹ ^ 2) (-T 1 - T 5 : ℤ[T;T⁻¹]) = -T (-2) - T (-10) := by
    simp only [map_sub, map_neg, eval₂_T, zpow_ofNat, ← pow_mul, Units.val_pow_eq_pow_val, aT_inv,
      T_pow]
    norm_num
  rw [h5]
  refine mul_left_cancel₀ (a := (T 4 : ℤ[T;T⁻¹])) (fun h => by simp [h] at h4) ?_
  rw [delta_eq]
  have e1 : (T 4 : ℤ[T;T⁻¹]) = T 2 * T 2 := by rw [← T_add]; norm_num
  have e2 : (T (-4) : ℤ[T;T⁻¹]) = T (-2) * T (-2) := by rw [← T_add]; norm_num
  have e3 : (T (-10) : ℤ[T;T⁻¹]) = T (-2) * T (-2) * T (-2) * T (-2) * T (-2) := by
    simp only [← T_add]; norm_num
  have e4 : (T 2 : ℤ[T;T⁻¹]) * T (-2) = 1 := by rw [← T_add]; simp
  rw [e1, e2] at h1
  rw [e1, e3]
  generalize (T 2 : ℤ[T;T⁻¹]) = p at *
  generalize (T (-2) : ℤ[T;T⁻¹]) = q at *
  linear_combination h1 + (p + q) * (q - p - q ^ 3 * (p * q + 1)) * e4

end proved

/-! ### What the main theorem says for these braids -/

theorem burauInt_append (u v : BraidWord (n + 1)) : burauInt (u ++ v) = burauInt u * burauInt v := by
  rw [burauInt, BraidWord.toBraid_append, map_mul, Units.val_mul]; rfl

theorem burauInt_single (i : Fin (n + 1 - 1)) :
    burauInt [(i, 1)] = blk (BraidGroup.strand i) (BraidGroup.strandSucc i) 2 (-1) 1 0 := by
  rw [burauInt, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_one, zpow_one,
    burau_sigma, coe_burauGL, Units.val_neg, Units.val_one, burauMatrix_neg_one]

theorem burauInt_torus44 : burauInt torus44 =
    !![3, -2, 2, -2; 2, -1, 2, -2; 2, -2, 3, -2; 2, -2, 2, -1] := by
  have h1 : burauInt ([(0, 1), (1, 1), (2, 1)] : BraidWord (3 + 1)) = !![2, -2, 2, -1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by
    rw [show ([(0, 1), (1, 1), (2, 1)] : BraidWord (3 + 1)) = [(0, 1)] ++ ([(1, 1)] ++ [(2, 1)])
      from rfl, burauInt_append, burauInt_append, burauInt_single, burauInt_single, burauInt_single]
    decide
  rw [torus44, burauInt_append, burauInt_append, h1]
  decide

/-- For `T(4,4)` the theorem says that `c_0 = 0` and that `c_1` is even. The true value is
`c_1 = ±12`. -/
theorem torus44_coeff (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion torus44.closure.jonesPolynomial m c) : c.coeff 0 = 0 ∧ 2 ∣ c.coeff 1 := by
  have h0 := coeff_mem_minorIdeal torus44 m c hV 0
  have h1 := coeff_mem_minorIdeal torus44 m c hV 1
  rw [burauInt_torus44] at h0 h1
  constructor
  · have h2 := minorIdeal_antitone _ (show 2 ≤ 3 - 2 * 0 by norm_num) h0
    refine (Submodule.mem_bot ℤ).1 ((Ideal.span_le.2 ?_ : minorIdeal _ 2 ≤ ⊥) h2)
    rintro _ ⟨f, g, rfl⟩
    refine (Submodule.mem_bot ℤ).2 ?_
    rw [det_fin_two]
    simp only [submatrix_apply]
    generalize f 0 = a; generalize f 1 = b; generalize g 0 = c'; generalize g 1 = d
    revert a b c' d; decide
  · refine Ideal.mem_span_singleton.1 ((Ideal.span_le.2 ?_ : minorIdeal _ 1 ≤ Ideal.span {(2 : ℤ)}) h1)
    rintro _ ⟨f, g, rfl⟩
    refine Ideal.mem_span_singleton.2 ?_
    rw [det_fin_one]
    simp only [submatrix_apply]
    generalize f 0 = a; generalize g 0 = b
    refine Int.dvd_of_emod_eq_zero ?_
    revert a b; decide

/-- For the trefoil the theorem says that `3` divides `c_0`. The true value is `c_0 = ±3`. -/
theorem trefoil_coeff (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion (twoStrand 3).closure.jonesPolynomial m c) : 3 ∣ c.coeff 0 := by
  have h0 := coeff_mem_minorIdeal (twoStrand 3) m c hV 0
  have hB : burauInt (twoStrand 3) = !![4, -3; 3, -2] := by
    rw [show twoStrand 3 = [(0, 1)] ++ ([(0, 1)] ++ [(0, 1)]) from rfl, burauInt_append,
      burauInt_append, burauInt_single]
    decide
  rw [hB] at h0
  refine Ideal.mem_span_singleton.1 ((Ideal.span_le.2 ?_ : minorIdeal _ 1 ≤ Ideal.span {(3 : ℤ)}) h0)
  rintro _ ⟨f, g, rfl⟩
  refine Ideal.mem_span_singleton.2 ?_
  rw [det_fin_one]
  simp only [submatrix_apply]
  generalize f 0 = a; generalize g 0 = b
  refine Int.dvd_of_emod_eq_zero ?_
  revert a b; decide

end JonesFitting
