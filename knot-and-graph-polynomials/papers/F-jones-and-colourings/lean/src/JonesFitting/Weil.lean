import JonesFitting.Main

/-!
# The Jones polynomial at a sixth root of unity

Let `a` be a complex unit of absolute value one such that `ω = -a⁻⁴` satisfies `1 + ω + ω² = 0`, so
that `t = a⁻⁴` is a primitive sixth root of unity. At this value the Temperley-Lieb algebra acts on
the functions on `(ℤ/3)^N` through translations twisted by a skew form (operators `U v`). A braid
permutes the operators `U v` in the same way as its Burau matrix at `-1` permutes the vectors `v`
modulo `3`. Counting fixed vectors gives the theorem of Lickorish and Millett for closed braids:
`|V(t)|² = 3 ^ d`.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory

namespace JonesFitting

/-! ### The skew form -/

section form

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The signs of the skew form on the strands. -/
def sg (i j : ℕ) : ℤ := if i < j then (-1) ^ (j - i) else if j < i then -(-1) ^ (i - j) else 0

theorem sg_skew (i j : ℕ) : sg i j = -sg j i := by
  unfold sg
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp
  · simp [h, h.not_gt]

theorem sg_add (k j : ℕ) :
    sg k j + sg (k + 1) j = (if j = k then 1 else 0) - (if j = k + 1 then 1 else 0) := by
  unfold sg
  rcases lt_trichotomy j k with h | h | h
  · have e : k + 1 - j = (k - j) + 1 := by omega
    simp only [h, h.not_gt, show ¬ (k + 1 < j) by omega, show j < k + 1 by omega, h.ne,
      show j ≠ k + 1 by omega, ite_true, ite_false, e, pow_succ]
    ring
  · subst h; simp
  · rcases Nat.lt_or_ge (k + 1) j with h' | h'
    · have e : j - k = (j - (k + 1)) + 1 := by omega
      simp only [h, h', h.ne', h'.ne', ite_true, ite_false, e, pow_succ]
      ring
    · have : j = k + 1 := by omega
      subst this; simp

/-- The skew form on `R ^ N` that the Burau matrices at `-1` preserve. -/
def om (x y : Fin N → R) : R := ∑ i : Fin N, ∑ j : Fin N, (sg i j : R) * x i * y j

theorem om_skew (x y : Fin N → R) : om x y = -om y x := by
  rw [om, om, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sg_skew]; push_cast; ring

theorem om_add_left (x x' y : Fin N → R) : om (x + x') y = om x y + om x' y := by
  simp only [om, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem om_smul_left (r : R) (x y : Fin N → R) : om (r • x) y = r * om x y := by
  simp only [om, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem om_add_right (x y y' : Fin N → R) : om x (y + y') = om x y + om x y' := by
  rw [om_skew, om_add_left, om_skew x y, om_skew x y']; ring

theorem om_smul_right (r : R) (x y : Fin N → R) : om x (r • y) = r * om x y := by
  rw [om_skew, om_smul_left, om_skew x y]; ring

theorem om_neg_left (x y : Fin N → R) : om (-x) y = -om x y := by
  rw [← neg_one_smul R x, om_smul_left]; ring

theorem om_neg_right (x y : Fin N → R) : om x (-y) = -om x y := by
  rw [← neg_one_smul R y, om_smul_right]; ring

theorem om_self (x : Fin N → R) : om x x = 0 := by
  have h : ∀ i j : Fin N, (sg i j : R) * x i * x j + (sg j i : R) * x j * x i = 0 := by
    intro i j; rw [sg_skew]; push_cast; ring
  -- split the double sum into the parts below and above the diagonal
  have h1 : om x x = ∑ p : Fin N × Fin N, (sg p.1 p.2 : R) * x p.1 * x p.2 := by
    rw [om, Fintype.sum_prod_type]
  rw [h1]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => h p.1 p.2) ?_ (by simp) (by simp)
  rintro ⟨i, j⟩ _ hne heq
  have : j = i := congrArg Prod.fst heq
  subst this
  exact hne (by simp [sg])

/-- The vector `e_k + e_{k+1}`. -/
def uv (R : Type*) [CommRing R] (N k : ℕ) : Fin N → R :=
  fun j => if (j : ℕ) = k ∨ (j : ℕ) = k + 1 then 1 else 0

theorem uv_eq {k : ℕ} (h : k + 1 < N) :
    uv R N k = Pi.single ⟨k, by omega⟩ 1 + Pi.single ⟨k + 1, h⟩ 1 := by
  ext j
  simp only [uv, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  by_cases h1 : (j : ℕ) = k <;> by_cases h2 : (j : ℕ) = k + 1 <;> simp [h1, h2]

theorem om_single (i : Fin N) (y : Fin N → R) :
    om (Pi.single i 1) y = ∑ j : Fin N, (sg i j : R) * y j := by
  rw [om, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem om_uv {k : ℕ} (h : k + 1 < N) (y : Fin N → R) :
    om (uv R N k) y = y ⟨k, by omega⟩ - y ⟨k + 1, h⟩ := by
  rw [uv_eq h, om_add_left, om_single, om_single, ← Finset.sum_add_distrib]
  have : ∀ j : Fin N, (sg k j : R) * y j + (sg (k + 1) j : R) * y j =
      (if j = ⟨k, by omega⟩ then y j else 0) - (if j = ⟨k + 1, h⟩ then y j else 0) := by
    intro j
    have e := congrArg (Int.cast : ℤ → R) (sg_add k j)
    push_cast at e
    rw [← add_mul, e]
    simp only [Fin.ext_iff]
    by_cases h1 : (j : ℕ) = k <;> by_cases h2 : (j : ℕ) = k + 1 <;> simp [h1, h2]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The skew form pairs a vector with zero alternating sum and vanishing pairings to zero. -/
theorem om_zero_vec (y : Fin (N + 1) → R) :
    om (Pi.single 0 1) y = (∑ j : Fin (N + 1), (-1) ^ (j : ℕ) * y j) - y 0 := by
  rw [om_single, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [sg]

end form

/-! ### The Burau matrix of a braid at `-1`, and the form -/

section burau

variable {N : ℕ}

/-- The integer Burau matrix at `-1` of an element of the braid group. -/
def bz (b : BraidGroup N) : Matrix (Fin N) (Fin N) ℤ := (burau N (-1 : ℤˣ) b : GL (Fin N) ℤ)

theorem bz_one : bz (1 : BraidGroup N) = 1 := by simp [bz]

theorem bz_mul (b c : BraidGroup N) : bz (b * c) = bz b * bz c := by simp [bz]

theorem bz_inv_mul (b : BraidGroup N) : bz b⁻¹ * bz b = 1 := by
  rw [← bz_mul, inv_mul_cancel, bz_one]

theorem bz_mul_inv (b : BraidGroup N) : bz b * bz b⁻¹ = 1 := by
  rw [← bz_mul, mul_inv_cancel, bz_one]

theorem lt_of_fin (i : Fin (N - 1)) : (i : ℕ) + 1 < N := by omega

theorem bz_sigma_mulVec (i : Fin (N - 1)) (y : Fin N → ℤ) :
    bz (BraidGroup.sigma i) *ᵥ y = y + om (uv ℤ N i) y • uv ℤ N i := by
  have hs : BraidGroup.strand i = ⟨i, by omega⟩ := by ext; simp
  have hs' : BraidGroup.strandSucc i = ⟨i + 1, lt_of_fin i⟩ := by ext; simp
  rw [bz, burau_sigma, coe_burauGL, burauMatrix_mulVec, burauRow_dotProduct,
    om_uv (lt_of_fin i), hs, hs', uv_eq (lt_of_fin i), burauCol, hs, hs']
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  push_cast
  split_ifs <;> ring

/-- The Burau matrix with entries modulo `3`. -/
def b3 (b : BraidGroup N) : Matrix (Fin N) (Fin N) (ZMod 3) :=
  (bz b).map (Int.castRingHom (ZMod 3))

theorem b3_one : b3 (1 : BraidGroup N) = 1 := by simp [b3, bz_one]

theorem b3_mul (b c : BraidGroup N) : b3 (b * c) = b3 b * b3 c := by
  rw [b3, bz_mul, Matrix.map_mul]; rfl

theorem om_cast {R : Type*} [CommRing R] (x y : Fin N → ℤ) :
    ((om x y : ℤ) : R) = om (fun i => (x i : R)) (fun i => (y i : R)) := by
  simp [om]

theorem uv_cast {R : Type*} [CommRing R] (k : ℕ) :
    (fun i => ((uv ℤ N k i : ℤ) : R)) = uv R N k := by
  ext i; simp [uv]

theorem map_mulVec_cast {R : Type*} [CommRing R] (M : Matrix (Fin N) (Fin N) ℤ) (y : Fin N → ℤ) :
    M.map (Int.castRingHom R) *ᵥ (fun i => (y i : R)) = fun i => ((M *ᵥ y) i : R) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

theorem exists_lift (y : Fin N → ZMod 3) : ∃ z : Fin N → ℤ, (fun i => (z i : ZMod 3)) = y := by
  choose z hz using fun i => ZMod.intCast_surjective (y i)
  exact ⟨z, funext hz⟩

theorem b3_sigma_mulVec (i : Fin (N - 1)) (y : Fin N → ZMod 3) :
    b3 (BraidGroup.sigma i) *ᵥ y = y + om (uv (ZMod 3) N i) y • uv (ZMod 3) N i := by
  obtain ⟨z, rfl⟩ := exists_lift y
  rw [b3, map_mulVec_cast, bz_sigma_mulVec]
  have h := om_cast (R := ZMod 3) (uv ℤ N i) z
  rw [uv_cast] at h
  rw [← h]
  ext j
  have h' := congrFun (uv_cast (R := ZMod 3) (N := N) i) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, ← h']

/-- The Burau matrices at `-1` preserve the skew form. -/
theorem om_bz (b : BraidGroup N) (x y : Fin N → ℤ) : om (bz b *ᵥ x) (bz b *ᵥ y) = om x y := by
  revert x y
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    intro x y
    simp only [bz_sigma_mulVec, om_add_left, om_add_right, om_smul_left, om_smul_right, om_self]
    rw [om_skew x (uv ℤ N i)]; ring
  | one => intro x y; simp [bz_one]
  | mul b c hb hc =>
    intro x y
    rw [bz_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb, hc]
  | inv b hb =>
    intro x y
    rw [← hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, bz_mul_inv, Matrix.one_mulVec,
      Matrix.one_mulVec]

end burau

/-! ### Twisted translations -/

section weil

variable {N : ℕ}

/-- The data of the special value: a complex unit `a` of absolute value one with
`1 + ω + ω² = 0` for `ω = -a⁻⁴`. -/
structure Special (a : ℂˣ) : Prop where
  conj : star (a : ℂ) = ((a⁻¹ : ℂˣ) : ℂ)
  root : 1 + (-((a⁻¹ : ℂˣ) : ℂ) ^ 4) + (-((a⁻¹ : ℂˣ) : ℂ) ^ 4) ^ 2 = 0

variable {a : ℂˣ} (ha : Special a)

/-- The cube root of unity `-a⁻⁴`. -/
noncomputable def om3 (a : ℂˣ) : ℂ := -((a⁻¹ : ℂˣ) : ℂ) ^ 4

include ha in
theorem om3_root : 1 + om3 a + om3 a ^ 2 = 0 := ha.root

include ha in
theorem om3_cube : om3 a ^ 3 = 1 := by linear_combination (om3 a - 1) * om3_root ha

/-- The additive character `k ↦ ω ^ k` of `ℤ/3`. -/
noncomputable def chi : AddChar (ZMod 3) ℂ := AddChar.zmodChar 3 (om3_cube ha)

theorem chi_one : chi ha 1 = om3 a := by
  rw [chi, AddChar.zmodChar_apply]; simp [ZMod.val_one]

theorem chi_two : chi ha 2 = om3 a ^ 2 := by
  rw [chi, AddChar.zmodChar_apply]; rfl

theorem chi_ne_one : chi ha ≠ 1 := by
  intro h
  have h1 := chi_one ha
  rw [h] at h1
  have h2 := om3_root ha
  rw [← h1] at h2
  simp at h2
  norm_num at h2

theorem chi_neg (k : ZMod 3) : chi ha (-k) = star (chi ha k) := AddChar.map_neg_eq_conj _ _

/-- The twisted translation by `v`. -/
noncomputable def U (v : Fin N → ZMod 3) : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ :=
  Matrix.of fun x y => if x = y + v then chi ha (-om v y) else 0

theorem U_mul (v w : Fin N → ZMod 3) : U ha v * U ha w = chi ha (-om v w) • U ha (v + w) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + w)]
  · simp only [U, of_apply, Matrix.smul_apply, smul_eq_mul, ite_true]
    by_cases h : x = y + w + v
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; abel), ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul, om_add_right, om_add_left]
      congr 1; ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h']; abel))]; simp
  · intro z _ hz
    simp [U, hz]
  · simp

theorem U_zero : U ha (0 : Fin N → ZMod 3) = 1 := by
  have h0 : ∀ y : Fin N → ZMod 3, om 0 y = 0 := fun y => by simp [om]
  ext x y
  simp [U, h0, Matrix.one_apply]

theorem U_comm (v w : Fin N → ZMod 3) :
    U ha w * U ha v = chi ha (-om v w) • (U ha v * U ha w) := by
  rw [U_mul, U_mul, smul_smul, ← AddChar.map_add_eq_mul, add_comm w v]
  congr 2
  rw [om_skew w v]
  have : (3 : ZMod 3) = 0 := rfl
  linear_combination om v w * this

theorem trace_U (v : Fin N → ZMod 3) : trace (U ha v) = if v = 0 then 3 ^ N else 0 := by
  by_cases h : v = 0
  · subst h; rw [U_zero, trace_one]; simp
  · simp only [Matrix.trace, Matrix.diag, U, of_apply, h, ite_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right]; intro h'; exact h (by simpa using h'.symm)

theorem U_star (v : Fin N → ZMod 3) : (U ha v)ᴴ = U ha (-v) := by
  ext x y
  simp only [conjTranspose_apply, U, of_apply]
  by_cases h : y = x + v
  · subst h
    simp only [ite_true, add_neg_cancel_right, ← chi_neg, neg_neg, om_neg_left, om_add_right,
      om_self, add_zero]
    congr 1; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h']; abel)), star_zero]

/-- Averaging over all translations gives the trace. -/
theorem sum_conj_U (v : Fin (N + 1) → ZMod 3) (hv : ∑ j : Fin (N + 1), (-1) ^ (j : ℕ) * v j = 0) :
    ∑ z, U ha z * U ha v * U ha (-z) = trace (U ha v) • 1 := by
  have h1 : ∀ z : Fin (N + 1) → ZMod 3, U ha z * U ha v * U ha (-z) = chi ha (om z v) • U ha v := by
    intro z
    rw [mul_assoc, U_comm ha (-z) v, mul_smul_comm, ← mul_assoc, U_mul, om_neg_right, om_self]
    simp [U_zero, om_neg_left]
  simp only [h1, ← Finset.sum_smul, trace_U]
  by_cases h : v = 0
  · subst h
    have h0 : ∀ y : Fin (N + 1) → ZMod 3, om y 0 = 0 := fun y => by simp [om]
    simp [h0, U_zero]
  · rw [ite_eq_right h, zero_smul]
    let ψ : AddChar (Fin (N + 1) → ZMod 3) ℂ :=
      { toFun := fun z => chi ha (om z v)
        map_zero_eq_one' := by simp [om]
        map_add_eq_mul' := fun x y => by rw [om_add_left, AddChar.map_add_eq_mul] }
    have hψ : ψ ≠ 1 := by
      intro h1
      have h2 : ∀ z, om z v = 0 := by
        intro z
        by_contra hz
        refine chi_ne_one ha ?_
        ext k
        have h3 : ψ ((k * (om z v)⁻¹) • z) = 1 := by rw [h1]; rfl
        change chi ha (om ((k * (om z v)⁻¹) • z) v) = 1 at h3
        have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        rwa [om_smul_left, mul_assoc, inv_mul_cancel₀ hz, mul_one] at h3
      apply h
      have h4 : v 0 = 0 := by
        have := h2 (Pi.single 0 1)
        rw [om_zero_vec, hv] at this
        simpa using this
      have h5 : ∀ k (hk : k < N + 1), v ⟨k, hk⟩ = 0 := by
        intro k
        induction k with
        | zero => intro _; exact h4
        | succ k ih =>
          intro hk
          have := h2 (uv (ZMod 3) (N + 1) k)
          rw [om_uv hk, ih (by omega)] at this
          simpa using this
      ext j; exact h5 j j.2
    have h6 : ∑ z, ψ z = 0 := AddChar.sum_eq_zero_of_ne_one hψ
    have h7 : ∑ z, chi ha (om z v) = 0 := h6
    rw [h7, zero_smul]

end weil

end JonesFitting
