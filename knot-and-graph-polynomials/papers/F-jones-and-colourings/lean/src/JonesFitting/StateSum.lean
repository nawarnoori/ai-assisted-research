import JonesFitting.Crossings

/-!
# The open trace as a sum of determinants

`FF t w X` is a sum of determinants over all choices of crossings of the word `w`. It is defined over
any ring with a unit `t`. The open trace of a braid is a unit times `FF t w 1`. The lowest coefficients
of `FF` in powers of `x = 1 + t` are the sums over crossings of the file `Crossings`.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

section general

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix of a letter over a ring with a unit `t`. At `t = -1` it is the Burau matrix. -/
def Al (t : Rˣ) (l : Fin (n + 1 - 1) × ℤˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  if l.2 = 1 then blk (idx l 0) (idx l 1) (1 - ((t⁻¹ : Rˣ) : R)) (-1) (-((t⁻¹ : Rˣ) : R)) 0
  else blk (idx l 0) (idx l 1) 0 (-(t : R)) (-1) (1 - (t : R))

/-- The coefficient of the matrix of a letter. -/
def mu (t : Rˣ) (l : Fin (n + 1 - 1) × ℤˣ) : R := if l.2 = 1 then -(t : R) else -((t⁻¹ : Rˣ) : R)

/-- The weights of the open trace. -/
def rat (t : Rˣ) (n : ℕ) (k : Fin (n + 1)) : R := if k = 0 then 0 else (t : R)

/-- The sum of determinants that gives the open trace of a word. -/
def FF (t : Rˣ) : BraidWord (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) R → R
  | [], X => (1 + diagonal (rat t n) * X).det
  | l :: w, X => mu t l * FF t w (X * Al t l) + (1 - mu t l) * FF t w (X * ZZ R n l.1)

theorem blk_map {S : Type*} [CommRing S] (φ : R →+* S) (j k : Fin (n + 1)) (p p' r r' : R) :
    (blk j k p p' r r').map φ = blk j k (φ p) (φ p') (φ r) (φ r') := by
  ext a b; simp only [blk, map_apply, of_apply]; split_ifs <;> simp

theorem ZZ_map {S : Type*} [CommRing S] (φ : R →+* S) (i : ℕ) : (ZZ R n i).map φ = ZZ S n i := by
  ext a b
  simp only [ZZ, map_apply, diagonal_apply]; split_ifs <;> simp

theorem Al_map {S : Type*} [CommRing S] (φ : R →+* S) (t : Rˣ) (l : Fin (n + 1 - 1) × ℤˣ) :
    (Al t l).map φ = Al (Units.map (φ : R →* S) t) l := by
  unfold Al
  split_ifs <;> simp [blk_map, ← map_inv]

theorem mu_map {S : Type*} [CommRing S] (φ : R →+* S) (t : Rˣ) (l : Fin (n + 1 - 1) × ℤˣ) :
    φ (mu t l) = mu (Units.map (φ : R →* S) t) l := by
  unfold mu
  split_ifs <;> simp [← map_inv]

theorem FF_map {S : Type*} [CommRing S] (φ : R →+* S) (t : Rˣ) (w : BraidWord (n + 1)) :
    ∀ X, φ (FF t w X) = FF (Units.map (φ : R →* S) t) w (X.map φ) := by
  induction w with
  | nil =>
    intro X
    rw [FF, FF, RingHom.map_det]
    congr 1
    ext i j
    have hr : φ (rat t n i) = rat (Units.map (φ : R →* S) t) n i := by
      unfold rat; split_ifs <;> simp
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, diagonal_mul, map_add, map_mul,
      Matrix.one_apply, hr]
    split_ifs <;> simp [hr]
  | cons l w ih =>
    intro X
    rw [FF, FF, map_add, map_mul, map_mul, map_sub, map_one, ih, ih, mu_map, Matrix.map_mul,
      Matrix.map_mul, Al_map, ZZ_map]

/-- At `t = -1` only the choice of no crossing remains. -/
theorem Al_neg_one (l : Fin (n + 1 - 1) × ℤˣ) : Al (-1 : Rˣ) l = toR R (bzl l) := by
  refine Matrix.mulVec_injective (funext fun z => ?_)
  rw [toR_bzl_mulVec, dv_dot (by have := l.1.2; omega)]
  have h01 : idx l 0 ≠ idx l 1 := by
    intro h; have := congrArg Fin.val h; simp [idx] at this
  have hb : ∀ p p' r r' : R, blk (idx l 0) (idx l 1) p p' r r' *ᵥ z = fun k =>
      if k = idx l 0 then p * z (idx l 0) + p' * z (idx l 1)
      else if k = idx l 1 then r * z (idx l 0) + r' * z (idx l 1) else z k := by
    intro p p' r r'
    ext k
    rw [Matrix.mulVec, dotProduct]
    by_cases h0 : k = idx l 0
    · rw [ite_eq_left h0, ← Finset.sum_subset (Finset.subset_univ {idx l 0, idx l 1}),
        Finset.sum_pair h01]
      · simp [blk, h0, h01.symm]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [blk, h0, hj.1, hj.2, Ne.symm hj.1]
    · by_cases h1 : k = idx l 1
      · rw [ite_eq_right h0, ite_eq_left h1, ← Finset.sum_subset (Finset.subset_univ {idx l 0, idx l 1}),
          Finset.sum_pair h01]
        · simp [blk, h1, h01.symm]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [blk, h1, hj.1, hj.2, Ne.symm hj.2]
      · rw [ite_eq_right h0, ite_eq_right h1, Finset.sum_eq_single k]
        · simp [blk, h0, h1]
        · intro j _ hj
          simp [blk, h0, h1, Ne.symm hj]
        · simp
  have hz0 : z ⟨l.1, by have := l.1.2; omega⟩ = z (idx l 0) := rfl
  have hz1 : z ⟨l.1 + 1, by have := l.1.2; omega⟩ = z (idx l 1) := rfl
  have hc0 : ∀ k : Fin (n + 1), k = idx l 0 ↔ (k : ℕ) = l.1 := fun k => by simp [idx, Fin.ext_iff]
  have hc1 : ∀ k : Fin (n + 1), k = idx l 1 ↔ (k : ℕ) = l.1 + 1 := fun k => by
    simp [idx, Fin.ext_iff]
  rw [hz0, hz1]
  rcases Int.units_eq_one_or l.2 with h | h
  · rw [Al, ite_eq_left h, hb]
    ext k
    simp only [hc0, hc1, sgn, h, uv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : (k : ℕ) = l.1
    · rw [ite_eq_left h0, ite_eq_left (Or.inl h0), (hc0 k).2 h0]; simp; ring
    · by_cases h1 : (k : ℕ) = l.1 + 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left (Or.inr h1), (hc1 k).2 h1]; simp
      · simp [h0, h1]
  · rw [Al, ite_eq_right (by rw [h]; decide), hb]
    ext k
    simp only [hc0, hc1, sgn, h, uv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : (k : ℕ) = l.1
    · rw [ite_eq_left h0, ite_eq_left (Or.inl h0), (hc0 k).2 h0]; simp
    · by_cases h1 : (k : ℕ) = l.1 + 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left (Or.inr h1), (hc1 k).2 h1]; simp; ring
      · simp [h0, h1]

theorem FF_neg_one (w : BraidWord (n + 1)) : ∀ X, FF (-1 : Rˣ) w X = Gs 0 w X := by
  induction w with
  | nil =>
    intro X
    rw [FF, Gs, burauInt_nil, toR_one, mul_one, MM]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_mul, rat, D₀]
    split_ifs <;> simp [sub_eq_add_neg]
  | cons l w ih =>
    intro X
    have hm : mu (-1 : Rˣ) l = (1 : R) := by unfold mu; split_ifs <;> simp
    rw [FF, hm, one_mul, sub_self, zero_mul, add_zero, ih, Gs, Gs, Al_neg_one, burauInt_cons, toR_mul,
      mul_assoc]

/-! ### The open trace -/

/-- The unit `a ^ (exponent sum)` of a word. -/
def uw (a : Rˣ) : BraidWord (n + 1) → Rˣ
  | [] => 1
  | l :: w => a ^ (l.2 : ℤ) * uw a w

theorem blk_zero_eq (l : Fin (n + 1 - 1) × ℤˣ) :
    blk (idx l 0) (idx l 1) (0 : R) 0 0 0 = ZZ R n l.1 := by
  ext a b
  have hc0 : ∀ k : Fin (n + 1), k = idx l 0 ↔ (k : ℕ) = l.1 := fun k => by simp [idx, Fin.ext_iff]
  have hc1 : ∀ k : Fin (n + 1), k = idx l 1 ↔ (k : ℕ) = l.1 + 1 := fun k => by
    simp [idx, Fin.ext_iff]
  simp only [blk, ZZ, of_apply, diagonal_apply, hc0, hc1]
  by_cases h : a = b
  · subst h; by_cases h0 : (a : ℕ) = l.1 <;> by_cases h1 : (a : ℕ) = l.1 + 1 <;> simp [h0, h1]
  · simp [h]

/-- A letter acts as the combination of two exterior powers that defines `FF`. -/
theorem letter_eq (a : Rˣ) (l : Fin (n + 1 - 1) × ℤˣ) :
    spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
        (jones (n + 1) a (BraidGroup.sigma l.1 ^ (l.2 : ℤ)) : TemperleyLieb R (jonesDelta a) (n + 1)) =
      ((a ^ (l.2 : ℤ) : Rˣ) : R) • (mu (a⁻¹ ^ 4) l • lam (conj a (Al (a⁻¹ ^ 4) l)) +
        (1 - mu (a⁻¹ ^ 4) l) • lam (conj a (ZZ R n l.1))) := by
  obtain ⟨i, ε⟩ := l
  have hj : (BraidGroup.strand i : Fin (n + 1)) = idx (i, ε) 0 := by ext; simp [idx]
  have hk : (BraidGroup.strandSucc i : Fin (n + 1)) = idx (i, ε) 1 := by ext; simp [idx]
  have hsp : spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) (e (jonesDelta a) i) =
      spinGenerator (a ^ 2) (idx (i, ε) 0) (idx (i, ε) 1) := by
    rw [← hj, ← hk]; exact spinRep_e _ _ _
  have h : ((idx (i, ε) 1 : Fin (n + 1)) : ℕ) = (idx (i, ε) 0 : Fin (n + 1)) + 1 := by simp [idx]
  rw [← blk_zero_eq]
  set b : R := ((a⁻¹ : Rˣ) : R) with hb
  have hab : (a : R) * b = 1 := a.mul_inv
  have hq : ((a ^ 2 : Rˣ) : R) = (a : R) ^ 2 := by simp
  have hq' : (((a ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = b ^ 2 := by rw [← inv_pow]; simp [hb]
  have hs : ((a⁻¹ ^ 2 : Rˣ) : R) = b ^ 2 := by simp [hb]
  have h4 : (a : R) ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, hab, one_pow]
  have h2 : (a : R) ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have ht : ((a⁻¹ ^ 4 : Rˣ) : R) = b ^ 4 := by simp [hb]
  have hti : (((a⁻¹ ^ 4)⁻¹ : Rˣ) : R) = (a : R) ^ 4 := by simp
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one, zpow_one, jones_sigma, jonesUnit_val, crossing_def, map_add, map_smul,
      map_smul, map_one, hsp]
    simp only [mu, Al, ite_true, ht, hti]
    rw [conj_blk a h, conj_blk a h, hq, hs]
    have key := one_add_smul_spinGenerator (a ^ 2) h (b ^ 2) (-b ^ 4) (1 - (a : R) ^ 4)
      (-(a : R) ^ 2) (-(a : R) ^ 2) 0 (by rw [hq']; linear_combination h4)
      (by linear_combination b ^ 2 * h2) (by linear_combination b ^ 2 * h2)
      (by rw [hq]; linear_combination h2) (by linear_combination h4)
    have e2 : blk (idx (i, 1) 0) (idx (i, 1) 1) (1 - (a : R) ^ 4) ((a : R) ^ 2 * -1)
        (b ^ 2 * -(a : R) ^ 4) 0 =
        blk (idx (i, 1) 0 : Fin (n + 1)) (idx (i, 1) 1) (1 - (a : R) ^ 4) (-(a : R) ^ 2) (-(a : R) ^ 2) 0 := by
      congr 1
      · ring
      · linear_combination (-(a : R) ^ 2) * h2
    rw [e2]
    simp only [mul_zero]
    rw [← key, smul_add, smul_smul]
    congr 2; linear_combination -b * hab
  · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one, _root_.zpow_neg_one, map_inv, jones_sigma,
      jonesUnit_inv_val, crossing_def, map_add, map_smul, map_smul, map_one, hsp]
    have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    simp only [mu, Al, hne, ite_false, ht, hti]
    rw [conj_blk a h, conj_blk a h, hq, hs]
    have key := one_add_smul_spinGenerator (a ^ 2) h ((a : R) ^ 2) (-(a : R) ^ 4) 0 (-b ^ 2)
      (-b ^ 2) (1 - b ^ 4) (by rw [hq']; linear_combination h2)
      (by linear_combination (a : R) ^ 2 * h2) (by linear_combination (a : R) ^ 2 * h2)
      (by rw [hq]; linear_combination h4) (by linear_combination h4)
    have e2 : blk (idx (i, -1) 0) (idx (i, -1) 1) 0 ((a : R) ^ 2 * -b ^ 4)
        (b ^ 2 * -1) (1 - b ^ 4) =
        blk (idx (i, -1) 0 : Fin (n + 1)) (idx (i, -1) 1) 0 (-b ^ 2) (-b ^ 2) (1 - b ^ 4) := by
      congr 1
      · linear_combination (-b ^ 2) * h2
      · ring
    rw [e2]
    simp only [mul_zero]
    rw [← key, smul_add, smul_smul]
    congr 2; linear_combination -(a : R) * hab

/-- **The open trace of a word** is a unit times `FF`. -/
theorem openTrace_word (a : Rˣ) (w : BraidWord (n + 1)) : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
    openTrace (a ^ 2) (lam (conj a X) * spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
      (jones (n + 1) a w.toBraid : TemperleyLieb R (jonesDelta a) (n + 1))) =
      (-((a ^ 2 : Rˣ) : R)) ^ (n + 1) * ((uw a w : Rˣ) : R) * FF (a⁻¹ ^ 4) w X := by
  induction w with
  | nil =>
    intro X
    rw [BraidWord.toBraid_nil, map_one, Units.val_one, map_one, mul_one, openTrace_lam, det_conj, uw,
      Units.val_one, mul_one, FF]
    rfl
  | cons l w ih =>
    intro X
    rw [BraidWord.toBraid_cons, map_mul, Units.val_mul, map_mul, letter_eq, smul_mul_assoc,
      mul_smul_comm, openTrace_smul, add_mul, mul_add, openTrace_add, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, openTrace_smul, openTrace_smul, ← mul_assoc, ← mul_assoc,
      ← lam_mul, ← lam_mul, ← conj_mul, ← conj_mul, ih, ih, uw, FF, Units.val_mul]
    ring

end general

/-! ### The lowest coefficients -/

section coefficients

open PowerSeries

variable {n : ℕ}

/-- `t = x - 1` as a unit of the ring of power series. -/
noncomputable def ts : ℤ⟦X⟧ˣ := isUnit_tS.unit

theorem ts_val : (ts : ℤ⟦X⟧) = X - 1 := rfl

/-- The determinant of a term over a ring with a unit `t`; compare `det_near_mem`. -/
theorem det_near_mem' {R : Type*} [CommRing R] (t : Rˣ) {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    {k : ℕ} {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : Near (1 + (t : R)) B k Y) :
    (1 + diagonal (rat t n) * Y).det ∈ mixedIdeal (1 + (t : R)) (toR R (1 - B)) (n - 2 * k) := by
  obtain ⟨ι, _, Z, u, v, hc, hX⟩ := h
  have e : 1 + diagonal (rat t n) * Y = toR R (1 - B) + (1 + (t : R)) • (Y - Z) +
      ∑ i : Option ι, vecMulVec (i.elim (Pi.single 0 (-(t : R))) fun i => -u i)
        (i.elim (Y 0) v) := by
    have hB : toR R (1 - B) = 1 - toR R B := by
      ext b c; by_cases h : b = c <;> simp [toR, h]
    have hsum : ∑ i, vecMulVec (-u i) (v i) = -∑ i, vecMulVec (u i) (v i) := by
      simp [neg_vecMulVec]
    have hS : ∑ i, vecMulVec (u i) (v i) = Y - toR R B - (1 + (t : R)) • Z := by rw [hX]; abel
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [hsum, hS, hB]
    ext b c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      diagonal_mul, vecMulVec_apply, smul_eq_mul, rat, Pi.single_apply]
    by_cases hb : b = 0
    · subst hb; simp only [ite_true]; ring
    · simp only [hb, ite_false]; ring
  rw [e]
  have := det_mem_mixedIdeal (1 + (t : R)) (toR R (1 - B)) (Y - Z)
    (fun i : Option ι => i.elim (Pi.single 0 (-(t : R))) fun i => -u i)
    (fun i : Option ι => i.elim (Y 0) v)
  refine (?_ : mixedIdeal _ _ _ ≤ mixedIdeal _ _ _) this
  refine iSup_mono fun l => Ideal.mul_mono_right (minorIdeal_antitone _ ?_)
  rw [Fintype.card_option]; omega

/-- The coefficient of `x ^ i` of an element of the mixed ideal. -/
theorem coeff_mixedIdeal (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (q : ℕ) {f : ℤ⟦X⟧}
    (hf : f ∈ mixedIdeal (X : ℤ⟦X⟧) (toR ℤ⟦X⟧ A) q) (i : ℕ) : coeff i f ∈ minorIdeal A (q - i) := by
  have hm : Monotone fun j => minorIdeal A (q - j) := fun _ _ h => minorIdeal_antitone A (by omega)
  refine (?_ : mixedIdeal (X : ℤ⟦X⟧) (toR ℤ⟦X⟧ A) q ≤ coeffIdeal _ hm) hf i
  refine iSup_le fun l => ?_
  refine Ideal.mul_le.2 fun g hg z hz => ?_
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hg
  rw [mul_assoc]
  refine Ideal.mul_mem_left _ _ ?_
  have hz' := minorIdeal_toR_le A (q - l) hz
  refine Submodule.span_induction (p := fun z _ => (X : ℤ⟦X⟧) ^ l * z ∈ coeffIdeal _ hm)
    ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨d, hd, rfl⟩ j
    have hd' : (Int.castRingHom ℤ⟦X⟧) d = PowerSeries.C d := by simp
    rw [hd', mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h
    · rw [mul_one, h]; exact hd
    · simp
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact Ideal.add_mem _ hx hy
  · intro r x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

theorem low_mul (𝔪 : Ideal ℤ) (g f : ℤ⟦X⟧) (i : ℕ) (h : ∀ b ≤ i, coeff b f ∈ 𝔪) :
    coeff i (g * f) ∈ 𝔪 := by
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (h _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega

theorem main_mul (𝔪 : Ideal ℤ) (g f : ℤ⟦X⟧) (i : ℕ) (h : ∀ b < i, coeff b f ∈ 𝔪) :
    coeff i (g * f) - coeff 0 g * coeff i f ∈ 𝔪 := by
  rw [coeff_mul, ← Finset.add_sum_erase _ _ (show (0, i) ∈ Finset.HasAntidiagonal.antidiagonal i by simp),
    add_sub_cancel_left]
  refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (h _ ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
  have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 h2
  by_contra h4
  exact h1 (Prod.ext (by simp; omega) (by simp; omega))

/-- The coefficient of a letter is `1 + x ν`, and `ν` has the constant coefficient `-ε`. -/
theorem mu_ts (l : Fin (n + 1 - 1) × ℤˣ) : ∃ ν : ℤ⟦X⟧, mu ts l = 1 + X * ν ∧
    coeff 0 ν = -(sgn ℤ l) := by
  have h1 : (X : ℤ⟦X⟧) = 1 + (ts : ℤ⟦X⟧) := by rw [ts_val]; ring
  rcases Int.units_eq_one_or l.2 with h | h
  · refine ⟨-1, ?_, by simp [sgn, h]⟩
    rw [mu, ite_eq_left h, h1]; ring
  · refine ⟨-((ts⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧), ?_, ?_⟩
    · rw [mu, ite_eq_right (by rw [h]; decide), h1]
      have := ts.mul_inv
      linear_combination this
    · have h2 := congrArg (constantCoeff (R := ℤ)) ts.mul_inv
      rw [map_mul, ts_val] at h2
      simp only [map_sub, constantCoeff_X, map_one, zero_sub] at h2
      rw [coeff_zero_eq_constantCoeff_apply, map_neg]
      simp only [sgn, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg]
      linarith

theorem near_Al {S : Type*} [CommRing S] (t : Sˣ) (l : Fin (n + 1 - 1) × ℤˣ) :
    Near (1 + (t : S)) (bzl l) 0 (Al t l) := by
  have h01 : idx l 0 ≠ idx l 1 := by
    intro h; have := congrArg Fin.val h; simp [idx] at this
  have h1 : bzl l = Al (-1 : ℤˣ) l := by
    rw [Al_neg_one]; ext i j; simp [toR]
  have ht := t.mul_inv
  rw [h1]
  unfold Al
  split_ifs with h
  · have := near_blk (n := n + 1) h01 (1 + (t : S)) 2 (-1) 1 0 (-((t⁻¹ : Sˣ) : S)) 0 (-((t⁻¹ : Sˣ) : S)) 0
    convert this using 2 <;> first
      | (simp; done) | (push_cast; ring1) | (push_cast; linear_combination ht)
      | (push_cast; linear_combination -ht)
  · have := near_blk (n := n + 1) h01 (1 + (t : S)) 0 1 (-1) 2 0 (-1) 0 (-1)
    convert this using 2 <;> first
      | (simp; done) | (push_cast; ring1) | (push_cast; linear_combination ht)
      | (push_cast; linear_combination -ht)

theorem near_ZZ {S : Type*} [CommRing S] (t : Sˣ) (l : Fin (n + 1 - 1) × ℤˣ) :
    Near (1 + (t : S)) (bzl l) 1 (ZZ S n l.1) := by
  have h01 : idx l 0 ≠ idx l 1 := by
    intro h; have := congrArg Fin.val h; simp [idx] at this
  have h1 : bzl l = Al (-1 : ℤˣ) l := by
    rw [Al_neg_one]; ext i j; simp [toR]
  rw [h1, ← blk_zero_eq]
  unfold Al
  split_ifs with h
  · exact near_blk_zero h01 _ _ _ _ _
  · exact near_blk_zero h01 _ _ _ _ _

/-- **The coefficient of `x ^ K`** of the state sum is the sum over all choices of `K` crossings, and
the lower coefficients vanish, modulo any ideal that contains the minors of `1 - B` of size
`n - 2 K + 1`. This is the count in the proof of Lemma 15.1 of the paper. -/
theorem coeff_FF (𝔪 : Ideal ℤ) (Bt : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (K : ℕ)
    (hm : minorIdeal (1 - Bt) (n - (2 * K - 1)) ≤ 𝔪) (w : BraidWord (n + 1)) :
    ∀ (k : ℕ) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
      Near (X : ℤ⟦X⟧) P k Y → P * burauInt w = Bt → k ≤ K →
      (∀ i, i + k < K → coeff i (FF ts w Y) ∈ 𝔪) ∧
      coeff (K - k) (FF ts w Y) - Gs (K - k) w (Y.map (constantCoeff (R := ℤ))) ∈ 𝔪 := by
  have hx : (X : ℤ⟦X⟧) = 1 + (ts : ℤ⟦X⟧) := by rw [ts_val]; ring
  -- the case in which all crossings are chosen
  have hlast : ∀ (w : BraidWord (n + 1)) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ⟦X⟧),
      coeff 0 (FF ts w Y) = Gs 0 w (Y.map (constantCoeff (R := ℤ))) := by
    intro w Y
    rw [coeff_zero_eq_constantCoeff_apply, FF_map, ← FF_neg_one]
    congr 1
    ext; simp [ts_val]
  induction w with
  | nil =>
    intro k Y P hY hP hk
    rw [burauInt_nil, mul_one] at hP
    subst hP
    have hd : ∀ i, 2 * k + i ≤ 2 * K - 1 → coeff i (FF ts [] Y) ∈ 𝔪 := by
      intro i hi
      have h1 := hY
      rw [hx] at h1
      have h2 := det_near_mem' ts h1
      rw [← hx] at h2
      exact hm (minorIdeal_antitone _ (by omega) (coeff_mixedIdeal _ _ h2 i))
    refine ⟨fun i hi => hd i (by omega), ?_⟩
    rcases Nat.lt_or_ge k K with h | h
    · obtain ⟨m, hm'⟩ : ∃ m, K - k = m + 1 := ⟨K - k - 1, by omega⟩
      have h1 := hd (K - k) (by omega)
      rw [hm'] at h1 ⊢
      rw [Gs, sub_zero]; exact h1
    · rw [show K - k = 0 by omega, hlast, sub_self]; exact 𝔪.zero_mem
  | cons l w ih =>
    intro k Y P hY hP hk
    rcases Nat.lt_or_ge k K with hkK | hkK
    swap
    · exact ⟨fun i hi => by omega, by rw [show K - k = 0 by omega, hlast, sub_self]; exact 𝔪.zero_mem⟩
    have hP' : P * bzl l * burauInt w = Bt := by rw [mul_assoc, ← burauInt_cons]; exact hP
    have hA : Near (X : ℤ⟦X⟧) (P * bzl l) k (Y * Al ts l) := by
      have := near_Al (n := n) ts l
      rw [← hx] at this
      exact hY.mul this
    have hZ : Near (X : ℤ⟦X⟧) (P * bzl l) (k + 1) (Y * ZZ ℤ⟦X⟧ n l.1) := by
      have := near_ZZ (n := n) ts l
      rw [← hx] at this
      exact hY.mul this
    obtain ⟨a1, a2⟩ := ih k _ _ hA hP' hk
    obtain ⟨z1, z2⟩ := ih (k + 1) _ _ hZ hP' hkK
    obtain ⟨ν, hν, hν0⟩ := mu_ts l
    set FA := FF ts w (Y * Al ts l)
    set FZ := FF ts w (Y * ZZ ℤ⟦X⟧ n l.1)
    have e : FF ts (l :: w) Y = FA + X * (ν * FA - ν * FZ) := by
      rw [FF, hν]; ring
    have mA : (Y * Al ts l).map (constantCoeff (R := ℤ)) =
        Y.map (constantCoeff (R := ℤ)) * toR ℤ (bzl l) := by
      rw [Matrix.map_mul, Al_map, ← Al_neg_one]
      congr 2
      ext; simp [ts_val]
    have mZ : (Y * ZZ ℤ⟦X⟧ n l.1).map (constantCoeff (R := ℤ)) =
        Y.map (constantCoeff (R := ℤ)) * ZZ ℤ n l.1 := by rw [Matrix.map_mul, ZZ_map]
    rw [mA] at a2
    rw [mZ] at z2
    constructor
    · intro i hi
      rw [e, map_add]
      refine Ideal.add_mem _ (a1 i hi) ?_
      cases i with
      | zero => rw [coeff_zero_X_mul]; exact 𝔪.zero_mem
      | succ i =>
        rw [coeff_succ_X_mul, map_sub]
        exact Ideal.sub_mem _ (low_mul 𝔪 _ _ _ fun b hb => a1 b (by omega))
          (low_mul 𝔪 _ _ _ fun b hb => z1 b (by omega))
    · obtain ⟨m, hm'⟩ : ∃ m, K - k = m + 1 := ⟨K - k - 1, by omega⟩
      rw [show K - (k + 1) = m by omega] at z2
      rw [hm'] at a2 ⊢
      rw [e, map_add, coeff_succ_X_mul, map_sub, Gs]
      have h1 := low_mul 𝔪 ν FA m fun b hb => a1 b (by omega)
      have h2 := main_mul 𝔪 ν FZ m fun b hb => z1 b (by omega)
      rw [hν0] at h2
      have h3 := Ideal.mul_mem_left 𝔪 (sgn ℤ l) z2
      have := Ideal.add_mem _ (Ideal.add_mem _ a2 h1) (Ideal.sub_mem _ h3 h2)
      convert this using 1
      ring

end coefficients

end JonesFitting
