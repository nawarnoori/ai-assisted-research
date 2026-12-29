import JonesFitting.Final
import JonesFitting.Tests

/-!
# Adding a trivial component or a trefoil to a closed braid

`w.strandIncl` adds a split trivial component. `addTrefoil w` adds a strand and the letters
`σ_last ^ 3`; its closure is a connected sum with a trefoil. Both multiply the polynomial `c` of
the expansion by an explicit polynomial. If the Burau matrix is the identity modulo `3`, then `d` is
the number of strands minus one.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory Module LaurentPolynomial

namespace JonesFitting

variable {n : ℕ}

/-! ### The number `d` when the Burau matrix is trivial modulo `3` -/

theorem fx_of_b3 {b : BraidGroup (n + 1)} (h : b3 b = 1) : fx b = n + 1 := by
  have : LinearMap.ker (b3 b - 1).mulVecLin = ⊤ := by
    rw [h, sub_self]; ext y; simp
  rw [fx, this, finrank_top]; simp

theorem d3_of_b3 (w : BraidWord (n + 1)) (h : b3 w.toBraid = 1) : d3 (homologyModel w) = n := by
  have h1 := fx_eq (homologyModel w) w (homologyModelEquiv w)
  rw [fx_of_b3 h] at h1
  omega

/-- The Burau matrix after adding a strand, on the old strands and on the new one. -/
theorem bz_strandIncl (b : BraidGroup (n + 1)) : ∀ y : Fin (n + 2) → ℤ,
    (∀ i : Fin (n + 1), (bz (BraidGroup.strandIncl b) *ᵥ y) i.castSucc =
      (bz b *ᵥ fun j => y j.castSucc) i) ∧
    (bz (BraidGroup.strandIncl b) *ᵥ y) (Fin.last _) = y (Fin.last _) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma k =>
    intro y
    have hk : (k : ℕ) < n := k.2
    have h1 : bz (BraidGroup.strandIncl (BraidGroup.sigma k)) *ᵥ y =
        y + om (uv ℤ (n + 2) k) y • uv ℤ (n + 2) k := by
      rw [BraidGroup.strandIncl_sigma]; exact bz_sigma_mulVec (N := n + 2) k.castSucc y
    rw [h1, bz_sigma_mulVec, om_uv (by omega), om_uv (by omega)]
    refine ⟨fun i => by simp [uv], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, uv, Fin.val_last]
    rw [ite_eq_right (by omega)]; simp
  | one => intro y; simp [bz_one]
  | mul b c hb hc =>
    intro y
    rw [map_mul, bz_mul, bz_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine ⟨fun i => ?_, by rw [(hb _).2, (hc _).2]⟩
    rw [(hb _).1]
    congr 2
    funext j; exact (hc y).1 j
  | inv b hb =>
    intro y
    have h := hb (bz (BraidGroup.strandIncl b)⁻¹ *ᵥ y)
    rw [Matrix.mulVec_mulVec, bz_mul_inv, Matrix.one_mulVec] at h
    rw [map_inv]
    refine ⟨fun i => ?_, h.2.symm⟩
    have h2 : (fun j : Fin (n + 1) => y j.castSucc) =
        bz b *ᵥ fun j => (bz (BraidGroup.strandIncl b)⁻¹ *ᵥ y) j.castSucc := funext h.1
    rw [h2, Matrix.mulVec_mulVec, bz_inv_mul, Matrix.one_mulVec]

theorem b3_strandIncl {b : BraidGroup (n + 1)} (h : b3 b = 1) :
    b3 (BraidGroup.strandIncl b) = 1 := by
  refine Matrix.mulVec_injective (funext fun y => ?_)
  obtain ⟨z, rfl⟩ := exists_lift y
  rw [Matrix.one_mulVec, b3, map_mulVec_cast]
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [(bz_strandIncl b z).2]
  · rw [(bz_strandIncl b z).1]
    have h1 := congrFun (map_mulVec_cast (R := ZMod 3) (bz b) (fun j => z j.castSucc)) i
    change (b3 b *ᵥ _) i = _ at h1
    rw [h, Matrix.one_mulVec] at h1
    exact h1.symm

/-! ### The two operations -/

/-- Add a strand and three positive crossings between the last two strands. -/
def addTrefoil (w : BraidWord (n + 1)) : BraidWord (n + 2) :=
  w.strandIncl ++ ([(Fin.last n, 1), (Fin.last n, 1), (Fin.last n, 1)] : BraidWord (n + 2))

theorem addTrefoil_toBraid (w : BraidWord (n + 1)) : (addTrefoil w).toBraid =
    BraidGroup.strandIncl w.toBraid * BraidGroup.sigma (n := n + 2) (Fin.last n) ^ 3 := by
  rw [addTrefoil, BraidWord.toBraid_append, BraidWord.toBraid_strandIncl]
  congr 1

theorem b3_addTrefoil {w : BraidWord (n + 1)} (h : b3 w.toBraid = 1) :
    b3 (addTrefoil w).toBraid = 1 := by
  have h1 := b3_conj_cube (n := n + 1) 1 (Fin.last n)
  rw [one_mul, inv_one, mul_one] at h1
  rw [addTrefoil_toBraid, b3_mul, b3_strandIncl h, h1, one_mul]

theorem b3_word_strandIncl {w : BraidWord (n + 1)} (h : b3 w.toBraid = 1) :
    b3 w.strandIncl.toBraid = 1 := by
  rw [BraidWord.toBraid_strandIncl]; exact b3_strandIncl h

theorem jonesTrace_addTrefoil {R : Type*} [CommRing R] (a : Rˣ) (b : BraidGroup (n + 1)) :
    MarkovBraid.jonesTrace
      ⟨n + 1, BraidGroup.strandIncl b * BraidGroup.sigma (n := n + 2) (Fin.last n) ^ 3⟩ a =
    (((a⁻¹ : Rˣ) : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 12 - ((a⁻¹ : Rˣ) : R) ^ 16) *
      MarkovBraid.jonesTrace ⟨n, b⟩ a := by
  set s := BraidGroup.sigma (n := n + 2) (Fin.last n) with hs
  have h1 := MarkovBraid.jonesTrace_stabilize a b
  have h0 := MarkovBraid.jonesTrace_strandIncl a b
  have k2 := MarkovBraid.jonesTrace_skein a (BraidGroup.strandIncl b * s) 1 (Fin.last n)
  have k3 := MarkovBraid.jonesTrace_skein a (BraidGroup.strandIncl b * s ^ 2) 1 (Fin.last n)
  rw [← hs] at h1 k2 k3
  have e1 : BraidGroup.strandIncl b * s * s = BraidGroup.strandIncl b * s ^ 2 := by
    rw [pow_two, mul_assoc]
  have e2 : BraidGroup.strandIncl b * s ^ 2 * s = BraidGroup.strandIncl b * s ^ 3 := by
    rw [mul_assoc, ← pow_succ]
  have e3 : BraidGroup.strandIncl b * s ^ 2 * s⁻¹ = BraidGroup.strandIncl b * s := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel_right]
  simp only [mul_one, mul_inv_cancel_right, e1] at k2
  simp only [mul_one, e2, e3] at k3
  rw [h1, h0, jonesDelta_def] at k2
  rw [h1] at k3
  have hab := a.mul_inv
  set A := (a : R)
  set B := ((a⁻¹ : Rˣ) : R)
  set J := MarkovBraid.jonesTrace (R := R) ⟨n, b⟩ a
  set J2 := MarkovBraid.jonesTrace (R := R) ⟨n + 1, BraidGroup.strandIncl b * s ^ 2⟩ a
  set J3 := MarkovBraid.jonesTrace (R := R) ⟨n + 1, BraidGroup.strandIncl b * s ^ 3⟩ a
  have h4 : A ^ 4 * B ^ 4 = 1 := by rw [← mul_pow, hab, one_pow]
  have h2 : A ^ 2 * B ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have e4 : J2 = (-B ^ 2 - B ^ 10) * J := by
    linear_combination B ^ 4 * k2 - J2 * h4 - (B ^ 2 + B ^ 6) * J * h2
  rw [e4] at k3
  linear_combination B ^ 4 * k3 - J3 * h4 + (B ^ 4 + B ^ 12) * J * h2

/-- The Jones polynomial of the closure is determined by the trace at the unit `aT = T`. -/
theorem jones_mul_of_trace {n' : ℕ} (w : BraidWord (n + 1)) (w' : BraidWord (n' + 1))
    (P : ℤ[T;T⁻¹])
    (h : MarkovBraid.jonesTrace ⟨n', w'.toBraid⟩ aT =
      eval₂ C (aT⁻¹ ^ 2) P * MarkovBraid.jonesTrace ⟨n, w.toBraid⟩ aT) :
    w'.closure.jonesPolynomial = P * w.closure.jonesPolynomial := by
  refine jones_eq_of_trace _ _ ?_
  have hC : (Int.castRingHom ℤ[T;T⁻¹]) = C := Subsingleton.elim _ _
  rw [h, BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial, hC, map_mul]
  ring

theorem jones_strandIncl_word (w : BraidWord (n + 1)) :
    w.strandIncl.closure.jonesPolynomial = -(T 1 + T (-1)) * w.closure.jonesPolynomial := by
  refine jones_mul_of_trace w w.strandIncl _ ?_
  rw [BraidWord.toBraid_strandIncl, MarkovBraid.jonesTrace_strandIncl, jonesDelta_def]
  congr 1
  have h1 : (aT⁻¹ ^ 2) ^ (-1 : ℤ) = aT ^ 2 := by rw [_root_.zpow_neg_one, inv_pow, inv_inv]
  simp only [map_neg, map_add, eval₂_T, h1, _root_.zpow_one, Units.val_pow_eq_pow_val]
  ring

theorem jones_addTrefoil (w : BraidWord (n + 1)) :
    (addTrefoil w).closure.jonesPolynomial = (T 2 + T 6 - T 8) * w.closure.jonesPolynomial := by
  refine jones_mul_of_trace w (addTrefoil w) _ ?_
  rw [addTrefoil_toBraid, jonesTrace_addTrefoil]
  congr 1
  simp only [map_add, map_sub, eval₂_T, zpow_ofNat, ← pow_mul, Units.val_pow_eq_pow_val]

open Polynomial in
/-- The polynomial `c` of the trefoil: `t + t³ - t⁴ = t (3 - 5 x + 4 x² - x³)`. -/
noncomputable def cTrefoil : Polynomial ℤ := 3 - 5 * X + 4 * X ^ 2 - X ^ 3

theorem isExpansion_strandIncl {w : BraidWord (n + 1)} {m : ℤ} {c : Polynomial ℤ}
    (h : IsExpansion w.closure.jonesPolynomial m c) :
    IsExpansion w.strandIncl.closure.jonesPolynomial (m - 1) (-Polynomial.X * c) := by
  rw [IsExpansion, jones_strandIncl_word, h, Polynomial.eval₂_mul, Polynomial.eval₂_neg,
    Polynomial.eval₂_X, sub_eq_add_neg, T_add]
  have : (T 1 : ℤ[T;T⁻¹]) = T (-1) * T 2 := by rw [← T_add]; norm_num
  rw [this]; ring

theorem isExpansion_addTrefoil {w : BraidWord (n + 1)} {m : ℤ} {c : Polynomial ℤ}
    (h : IsExpansion w.closure.jonesPolynomial m c) :
    IsExpansion (addTrefoil w).closure.jonesPolynomial (m + 2) (cTrefoil * c) := by
  rw [IsExpansion, jones_addTrefoil, h, Polynomial.eval₂_mul, T_add]
  have e : cTrefoil.eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (T 2 + 1) =
      3 - 5 * (T 2 + 1) + 4 * (T 2 + 1) ^ 2 - (T 2 + 1) ^ 3 := by
    simp [cTrefoil, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow]
  have e6 : (T 6 : ℤ[T;T⁻¹]) = T 2 ^ 3 := by rw [T_pow]; norm_num
  have e8 : (T 8 : ℤ[T;T⁻¹]) = T 2 ^ 4 := by rw [T_pow]; norm_num
  rw [e, e6, e8]; ring

/-- Lowering the exponent `m` by `2` multiplies `c` by `t = x - 1`. -/
theorem isExpansion_shift {V : ℤ[T;T⁻¹]} {m : ℤ} {c : Polynomial ℤ} (h : IsExpansion V m c) (k : ℕ) :
    IsExpansion V (m - 2 * k) ((Polynomial.X - 1) ^ k * c) := by
  rw [IsExpansion, h, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_one, add_sub_cancel_right, T_pow, ← mul_assoc, ← T_add]
  congr 2; ring

/-! ### The words used as examples -/

/-- A closed braid on `d + 1` strands with trivial Burau matrix modulo `3` and with an expansion with
the polynomial `c`. -/
def Realises (d : ℕ) (c : Polynomial ℤ) : Prop :=
  ∃ (w : BraidWord (d + 1)) (m : ℤ), b3 w.toBraid = 1 ∧ IsExpansion w.closure.jonesPolynomial m c

theorem Realises.trefoil {d : ℕ} {c : Polynomial ℤ} (h : Realises d c) :
    Realises (d + 1) (cTrefoil * c) := by
  obtain ⟨w, m, h1, h2⟩ := h
  exact ⟨addTrefoil w, _, b3_addTrefoil h1, isExpansion_addTrefoil h2⟩

theorem Realises.trivial {d : ℕ} {c : Polynomial ℤ} (h : Realises d c) :
    Realises (d + 1) (-Polynomial.X * c) := by
  obtain ⟨w, m, h1, h2⟩ := h
  exact ⟨w.strandIncl, _, b3_word_strandIncl h1, isExpansion_strandIncl h2⟩

theorem Realises.shift {d : ℕ} {c : Polynomial ℤ} (h : Realises d c) (k : ℕ) :
    Realises d ((Polynomial.X - 1) ^ k * c) := by
  obtain ⟨w, m, h1, h2⟩ := h
  exact ⟨w, _, h1, isExpansion_shift h2 k⟩

/-- The unknot. -/
theorem realises_unknot : Realises 0 1 := by
  refine ⟨([] : BraidWord (0 + 1)), 0, by rw [BraidWord.toBraid_nil, b3_one], ?_⟩
  have h : (BraidWord.closure ([] : BraidWord (0 + 1))).jonesPolynomial = 1 := by
    refine jones_eq_of_trace _ _ ?_
    rw [BraidWord.toBraid_nil, MarkovBraid.jonesTrace_one_strand, map_one, mul_one]
  rw [IsExpansion, h]; simp

theorem Realises.trefoils {d : ℕ} {c : Polynomial ℤ} (h : Realises d c) (k : ℕ) :
    Realises (d + k) (cTrefoil ^ k * c) := by
  induction k with
  | zero => simpa using h
  | succ k ih => have := ih.trefoil; rwa [← mul_assoc, ← pow_succ'] at this

theorem Realises.trivials {d : ℕ} {c : Polynomial ℤ} (h : Realises d c) (k : ℕ) :
    Realises (d + k) ((-Polynomial.X) ^ k * c) := by
  induction k with
  | zero => simpa using h
  | succ k ih => have := ih.trivial; rwa [← mul_assoc, ← pow_succ'] at this

end JonesFitting
