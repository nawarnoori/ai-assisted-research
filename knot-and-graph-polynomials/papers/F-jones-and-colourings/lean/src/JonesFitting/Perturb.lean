import JonesFitting.Pairing
import JonesFitting.Schur

/-!
# Region colours, Burau matrices and determinants

The region colours of a word follow the Burau matrices at `t = -1`. The sums over one or two crossings
that give the coefficients `c_1` and `c_2` are evaluated in terms of the tensor `Q`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The colours of the strands that belong to region colours. -/
def col (a : ℕ → R) : Fin (n + 1) → R := fun k => a k + a (k + 1)

/-- The covector that belongs to region colours. -/
def kap (a : ℕ → R) (z : Fin (n + 1) → R) : R := ∑ k : Fin (n + 1), (a (k + 1) - a k) * z k

/-- The Burau matrix of a letter at `t = -1`. -/
def bzl (l : Fin (n + 1 - 1) × ℤˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  bz (BraidGroup.sigma l.1 ^ (l.2 : ℤ))

/-- The difference of the coordinates `i` and `i + 1`. -/
def dv (R : Type*) [CommRing R] (n i : ℕ) : Fin (n + 1) → R :=
  fun k => (if (k : ℕ) = i then 1 else 0) - if (k : ℕ) = i + 1 then 1 else 0

theorem dv_dot {i : ℕ} (h : i + 1 < n + 1) (z : Fin (n + 1) → R) :
    dv R n i ⬝ᵥ z = z ⟨i, by omega⟩ - z ⟨i + 1, h⟩ := by
  have h1 : ∀ (j : ℕ) (hj : j < n + 1),
      ∑ k : Fin (n + 1), (if (k : ℕ) = j then (1 : R) else 0) * z k = z ⟨j, hj⟩ := by
    intro j hj
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
    · simp
  simp only [dotProduct, dv, sub_mul, Finset.sum_sub_distrib]
  rw [h1, h1]

theorem bzl_eq (l : Fin (n + 1 - 1) × ℤˣ) :
    bzl l = 1 + vecMulVec ((l.2 : ℤ) • uv ℤ (n + 1) l.1) (dv ℤ n l.1) := by
  have hi : (l.1 : ℕ) + 1 < n + 1 := by have := l.1.2; omega
  refine mat_ext fun y => ?_
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dv_dot hi, ← om_uv hi]
  obtain ⟨i, ε⟩ := l
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [bzl, Units.val_one, _root_.zpow_one, bz_sigma_mulVec]
    ext k; simp [mul_comm]
  · rw [bzl, Units.val_neg, Units.val_one, _root_.zpow_neg_one, bz_sigma_inv_mulVec]
    ext k; simp [mul_comm]; ring

theorem toR_bzl_mulVec (l : Fin (n + 1 - 1) × ℤˣ) (z : Fin (n + 1) → R) :
    toR R (bzl l) *ᵥ z = z + (sgn R l * (dv R n l.1 ⬝ᵥ z)) • uv R (n + 1) l.1 := by
  have h : toR R (bzl l) = 1 + vecMulVec (sgn R l • uv R (n + 1) l.1) (dv R n l.1) := by
    ext i j
    rw [toR, bzl_eq, map_apply, Matrix.add_apply, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply]
    simp only [map_add, map_mul, Pi.smul_apply, smul_eq_mul, uv, dv, map_sub, sgn]
    congr 1
    · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    · congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
  rw [h, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  ext k; simp; ring

theorem kap_add (a : ℕ → R) (y z : Fin (n + 1) → R) : kap a (y + z) = kap a y + kap a z := by
  simp only [kap, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kap_smul (a : ℕ → R) (r : R) (z : Fin (n + 1) → R) : kap a (r • z) = r * kap a z := by
  simp only [kap, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kap_single (a : ℕ → R) (k : Fin (n + 1)) : kap a (Pi.single k 1) = a (k + 1) - a k := by
  rw [kap, Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem kap_uv (a : ℕ → R) {i : ℕ} (h : i + 1 < n + 1) :
    kap a (uv R (n + 1) i) = a (i + 2) - a i := by
  rw [uv_eq h, kap_add, kap_single, kap_single]; ring

theorem kap_turn (a : ℕ → R) {i : ℕ} (h : i + 1 < n + 1) (e : R) (z : Fin (n + 1) → R) :
    kap (turn i e a) z = kap a z - e * (a i - a (i + 2)) * (dv R n i ⬝ᵥ z) := by
  rw [kap, kap, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [turn, dv]
  by_cases h1 : (k : ℕ) = i
  · simp [h1]; ring
  · by_cases h2 : (k : ℕ) = i + 1
    · simp [h2]; ring
    · simp [h1, h2]

theorem kap_bzl (l : Fin (n + 1 - 1) × ℤˣ) (a : ℕ → R) (z : Fin (n + 1) → R) :
    kap a (toR R (bzl l) *ᵥ z) = kap (turn l.1 (sgn R l) a) z := by
  have hi : (l.1 : ℕ) + 1 < n + 1 := by have := l.1.2; omega
  rw [toR_bzl_mulVec, kap_add, kap_smul, kap_uv a hi, kap_turn a hi]; ring

theorem col_turn (i : ℕ) (e : R) (a : ℕ → R) :
    (col (turn i e a) : Fin (n + 1) → R) = col a - (e * (a i - a (i + 2))) • uv R (n + 1) i := by
  ext k
  simp only [col, turn, uv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : (k : ℕ) = i
  · simp [h1]; ring
  · by_cases h2 : (k : ℕ) = i + 1
    · simp [h2]; ring
    · simp [h1, h2]

theorem col_bzl (l : Fin (n + 1 - 1) × ℤˣ) (a : ℕ → R) :
    toR R (bzl l) *ᵥ (col (turn l.1 (sgn R l) a) : Fin (n + 1) → R) = col a := by
  have hi : (l.1 : ℕ) + 1 < n + 1 := by have := l.1.2; omega
  have h1 : (dv R n l.1 ⬝ᵥ col (turn l.1 (sgn R l) a)) = a l.1 - a (l.1 + 2) := by
    rw [dv_dot hi]
    simp only [col, turn_at]
    rw [turn_ne (by omega), turn_ne (by omega)]; ring
  rw [toR_bzl_mulVec, h1, col_turn]
  abel

theorem toR_mul (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    toR R (A * B) = toR R A * toR R B := Matrix.map_mul

theorem toR_one : toR R (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) = 1 := by simp [toR]

theorem burauInt_cons (l : Fin (n + 1 - 1) × ℤˣ) (w : BraidWord (n + 1)) :
    burauInt (l :: w) = bzl l * burauInt w := by
  change bz (BraidWord.toBraid (l :: w)) = bzl l * bz w.toBraid
  rw [BraidWord.toBraid_cons, bz_mul]; rfl

theorem burauInt_nil : burauInt ([] : BraidWord (n + 1)) = 1 := by
  change bz (BraidWord.toBraid []) = 1
  rw [BraidWord.toBraid_nil, bz_one]

theorem kap_burau (u : BraidWord (n + 1)) : ∀ (a : ℕ → R) (z : Fin (n + 1) → R),
    kap a (toR R (burauInt u) *ᵥ z) = kap (after u a) z := by
  induction u with
  | nil => intro a z; rw [burauInt_nil, toR_one, Matrix.one_mulVec]; rfl
  | cons l u ih =>
    intro a z
    rw [burauInt_cons, toR_mul, ← Matrix.mulVec_mulVec, kap_bzl, ih]; rfl

theorem col_burau (u : BraidWord (n + 1)) : ∀ a : ℕ → R,
    toR R (burauInt u) *ᵥ (col (after u a) : Fin (n + 1) → R) = col a := by
  induction u with
  | nil => intro a; rw [burauInt_nil, toR_one, Matrix.one_mulVec]; rfl
  | cons l u ih =>
    intro a
    rw [burauInt_cons, toR_mul, ← Matrix.mulVec_mulVec, after, ih, col_bzl]

/-- The inverse of the Burau matrix of a word. -/
def binv (u : BraidWord (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := bz u.toBraid⁻¹

theorem binv_mul (u : BraidWord (n + 1)) : toR R (binv u) * toR R (burauInt u) = 1 := by
  rw [← toR_mul]; exact (congrArg (toR R) (bz_inv_mul _)).trans toR_one

theorem mul_binv (u : BraidWord (n + 1)) : toR R (burauInt u) * toR R (binv u) = 1 := by
  rw [← toR_mul]; exact (congrArg (toR R) (bz_mul_inv _)).trans toR_one

theorem binv_col (u : BraidWord (n + 1)) (a : ℕ → R) :
    toR R (binv u) *ᵥ (col a : Fin (n + 1) → R) = col (after u a) := by
  rw [← col_burau u a, Matrix.mulVec_mulVec, binv_mul, Matrix.one_mulVec]

/-! ### Region colours of a vector -/

/-- The region colours of a colouring: `a 0 = 0` and `a (k + 1) = y k - a k`. -/
def reg (y : Fin (n + 1) → R) : ℕ → R
  | 0 => 0
  | k + 1 => (if h : k < n + 1 then y ⟨k, h⟩ else 0) - reg y k

theorem col_reg (y : Fin (n + 1) → R) : col (reg y) = y := by
  ext k; rw [col, reg, dite_eq_left k.2]; ring

theorem after_zero (u : BraidWord (n + 1)) : ∀ a : ℕ → R, after u a 0 = a 0 := by
  induction u with
  | nil => intro a; rfl
  | cons l u ih => intro a; rw [after, ih, turn_ne (by omega)]

theorem after_large (u : BraidWord (n + 1)) : ∀ (a : ℕ → R) (k : ℕ), n + 1 ≤ k → after u a k = a k := by
  induction u with
  | nil => intro a k _; rfl
  | cons l u ih =>
    intro a k hk
    rw [after, ih _ _ hk, turn_ne (by have := l.1.2; omega)]

/-- A colouring that the Burau matrix fixes has fixed region colours. -/
theorem after_of_fixed (u : BraidWord (n + 1)) (a : ℕ → R)
    (h : toR R (burauInt u) *ᵥ (col a : Fin (n + 1) → R) = col a) : after u a = a := by
  have h1 : (col (after u a) : Fin (n + 1) → R) = col a := by
    rw [← binv_col, ← h, Matrix.mulVec_mulVec, binv_mul, Matrix.one_mulVec, h]
  funext k
  induction k with
  | zero => exact after_zero u a
  | succ k ih =>
    by_cases hk : k < n + 1
    · have h2 := congrFun h1 ⟨k, hk⟩
      simp only [col] at h2
      rw [ih] at h2
      exact add_left_cancel h2
    · exact after_large u a _ (by omega)

/-! ### The matrix `1 - D₀ X` and its determinants -/

/-- The diagonal matrix with the entry `0` at the first place and `1` at the other places. -/
def D₀ (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  diagonal fun k => if k = 0 then 0 else 1

/-- The matrix whose determinant is the open trace of a braid at `t = -1`. -/
def MM (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  1 - D₀ R n * X

/-- The covectors of several region colours, as rows of a matrix. -/
def KK (n : ℕ) {ι : Type*} (a : ι → ℕ → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun j k => a j (k + 1) - a j k

/-- The colours of several region colours, as columns of a matrix. -/
def YY (n : ℕ) {ι : Type*} (a : ι → ℕ → R) : Matrix (Fin (n + 1)) ι R := Matrix.of fun k j => col (a j) k

/-- The region colours `a j` are fixed by the word `w` and the first strand has the colour `0`. -/
structure Fix0 {ι : Type*} (w : BraidWord (n + 1)) (a : ι → ℕ → R) : Prop where
  zero : ∀ j, a j 0 = 0
  one : ∀ j, a j 1 = 0
  fixed : ∀ j, after w (a j) = a j

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem KK_mul_apply (a : ι → ℕ → R) {κ : Type*} (U : Matrix (Fin (n + 1)) κ R) (j : ι) (s : κ) :
    (KK n a * U) j s = kap (a j) fun k => U k s := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem KK_mul_D₀ {w : BraidWord (n + 1)} {a : ι → ℕ → R} (ha : Fix0 w a) :
    (KK n a : Matrix ι (Fin (n + 1)) R) * D₀ R n = KK n a := by
  ext j k
  rw [D₀, mul_diagonal]
  by_cases h : k = 0
  · subst h; simp [KK, ha.zero, ha.one]
  · simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem B_mul_YY {w : BraidWord (n + 1)} {a : ι → ℕ → R} (ha : Fix0 w a) :
    toR R (burauInt w) * YY n a = YY n a := by
  ext k j
  have h := congrFun (col_burau w (a j)) k
  rw [ha.fixed] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem KK_mul_B {w : BraidWord (n + 1)} {a : ι → ℕ → R} (ha : Fix0 w a) :
    (KK n a : Matrix ι (Fin (n + 1)) R) * toR R (burauInt w) = KK n a := by
  ext j k
  have h := kap_burau w (a j) (Pi.single k 1)
  rw [ha.fixed, kap_single] at h
  rw [KK_mul_apply]
  refine Eq.trans ?_ h
  congr 1
  ext i; simp

/-- All determinants `det (MM ((1 - U Ψ) B))` follow from one of them that is invertible. -/
theorem det_MM {w : BraidWord (n + 1)} {a : ι → ℕ → R} (ha : Fix0 w a)
    (U' : Matrix (Fin (n + 1)) ι R) (Ψ' : Matrix ι (Fin (n + 1)) R)
    (hM : IsUnit (MM ((1 - U' * Ψ') * toR R (burauInt w))).det)
    (hH : IsUnit (KK n a * U').det) (hG : IsUnit (Ψ' * YY n a).det)
    (U : Matrix (Fin (n + 1)) ι R) (Ψ : Matrix ι (Fin (n + 1)) R) :
    (MM ((1 - U * Ψ) * toR R (burauInt w))).det * ((KK n a * U').det * (Ψ' * YY n a).det) =
      (MM ((1 - U' * Ψ') * toR R (burauInt w))).det * ((KK n a * U).det * (Ψ * YY n a).det) := by
  set B := toR R (burauInt w) with hB
  have h0 : ∀ (V : Matrix (Fin (n + 1)) ι R) (Φ : Matrix ι (Fin (n + 1)) R),
      MM ((1 - V * Φ) * B) = MM B + (D₀ R n * V) * (Φ * B) := by
    intro V Φ
    rw [MM, MM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have hK : ∀ V : Matrix (Fin (n + 1)) ι R, KK n a * (D₀ R n * V) = KK n a * V := fun V => by
    rw [← Matrix.mul_assoc, KK_mul_D₀ ha]
  have hY : ∀ Φ : Matrix ι (Fin (n + 1)) R, Φ * B * YY n a = Φ * YY n a := fun Φ => by
    rw [Matrix.mul_assoc, hB, B_mul_YY ha]
  have h1 : MM B * YY n a = 0 := by
    rw [MM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hB, B_mul_YY ha]
    ext k j
    rw [Matrix.sub_apply, D₀, diagonal_mul]
    by_cases h : k = 0
    · subst h; simp [YY, col, ha.zero, ha.one]
    · simp [h]
  have h2 : (KK n a : Matrix ι (Fin (n + 1)) R) * MM B = 0 := by
    rw [MM, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, KK_mul_D₀ ha, hB, KK_mul_B ha, sub_self]
  rw [h0] at hM ⊢
  rw [h0]
  have := det_perturb (MM B) (D₀ R n * U') (Ψ' * B) (YY n a) (KK n a) h1 h2 hM (by rwa [hK])
    (by rwa [hY]) (D₀ R n * U) (Ψ * B)
  simpa only [hK, hY] using this

end JonesFitting
