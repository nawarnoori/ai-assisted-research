import JonesFitting.StateSum

/-!
# Conjugates of letters

The word `conjW g i` is `g σ_i g⁻¹`. Its Burau matrix at `t = -1` is the identity plus a matrix of rank
one. Its tensor `Q` vanishes on colourings that it fixes. Three equal letters do not change `Q` mod 3.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The inverse word. -/
def winv : BraidWord (n + 1) → BraidWord (n + 1)
  | [] => []
  | l :: w => winv w ++ [(l.1, -l.2)]

theorem toBraid_append' (u v : BraidWord (n + 1)) :
    BraidWord.toBraid (u ++ v) = BraidWord.toBraid u * BraidWord.toBraid v := by
  induction u with
  | nil => rw [BraidWord.toBraid_nil, one_mul]; rfl
  | cons l u ih => rw [List.cons_append, BraidWord.toBraid_cons, ih, BraidWord.toBraid_cons, mul_assoc]

theorem toBraid_single (l : Fin (n + 1 - 1) × ℤˣ) :
    BraidWord.toBraid ([l] : BraidWord (n + 1)) = BraidGroup.sigma l.1 ^ (l.2 : ℤ) := by
  rw [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]

theorem toBraid_winv (w : BraidWord (n + 1)) : BraidWord.toBraid (winv w) = (BraidWord.toBraid w)⁻¹ := by
  induction w with
  | nil => rw [winv, BraidWord.toBraid_nil, inv_one]
  | cons l w ih =>
    rw [winv, toBraid_append', ih, toBraid_single, BraidWord.toBraid_cons, _root_.mul_inv_rev, ← _root_.zpow_neg]
    congr 2

/-- The word `g σ_i ^ k g⁻¹`. -/
def conjW (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (k : ℕ) : BraidWord (n + 1) :=
  g ++ (List.replicate k (i, 1) ++ winv g)

theorem toBraid_conjW (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (k : ℕ) :
    BraidWord.toBraid (conjW g i k) =
      BraidWord.toBraid g * BraidGroup.sigma i ^ k * (BraidWord.toBraid g)⁻¹ := by
  have h : BraidWord.toBraid (List.replicate k (i, 1) : BraidWord (n + 1)) = BraidGroup.sigma i ^ k := by
    induction k with
    | zero => rw [List.replicate_zero, BraidWord.toBraid_nil, pow_zero]
    | succ k ih => rw [List.replicate_succ, BraidWord.toBraid_cons, ih, pow_succ']; simp
  rw [conjW, toBraid_append', toBraid_append', toBraid_winv, h, mul_assoc]

theorem sgn_inv (l : Fin (n + 1 - 1) × ℤˣ) : sgn R (l.1, -l.2) = -sgn R l := by
  rcases Int.units_eq_one_or l.2 with h | h <;> simp [sgn, h]

theorem after_winv (g : BraidWord (n + 1)) : ∀ a : ℕ → R, after (winv g) (after g a) = a := by
  induction g with
  | nil => intro a; rfl
  | cons l g ih =>
    intro a
    rw [winv, after_append, after, after, after, ih]
    funext k
    have hs := sgn_inv (R := R) l
    simp only [hs]
    by_cases h : k = l.1 + 1
    · subst h
      rw [turn_at, turn_at, turn_ne (by omega), turn_ne (by omega)]; ring
    · rw [turn_ne h, turn_ne h]

/-- The term of a crossing does not change if the colours turn at this crossing. -/
theorem cross_turn (i : ℕ) (e : R) (a₁ a₂ a₃ a₄ : ℕ → R) :
    cross i (turn i e a₁) (turn i e a₂) (turn i e a₃) (turn i e a₄) = cross i a₁ a₂ a₃ a₄ := by
  have h0 : ∀ a : ℕ → R, turn i e a i = a i := fun a => turn_ne (by omega) _ _
  have h2 : ∀ a : ℕ → R, turn i e a (i + 2) = a (i + 2) := fun a => turn_ne (by omega) _ _
  simp only [cross, turn_at, h0, h2]
  ring

theorem QQ_winv (g : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ a₄ : ℕ → R,
    QQ (winv g) (after g a₁) (after g a₂) (after g a₃) (after g a₄) = -QQ g a₁ a₂ a₃ a₄ := by
  induction g with
  | nil => intros; simp [winv, QQ]
  | cons l g ih =>
    intro a₁ a₂ a₃ a₄
    have hs := sgn_inv (R := R) l
    rw [winv, QQ_append]
    simp only [after, ih, after_winv, QQ, hs, cross_turn]
    ring

/-- The value of the form on the vector of the conjugate `g σ_i g⁻¹` and a colouring. -/
def ht (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (a : ℕ → R) : R := after g a i - after g a (i + 2)

theorem turn_of_ht {i : ℕ} (e : R) {a : ℕ → R} (h : e * (a i - a (i + 2)) = 0) : turn i e a = a := by
  funext k
  by_cases hk : k = i + 1
  · subst hk; rw [turn_at, h, sub_zero]
  · rw [turn_ne hk]

theorem after_replicate (i : Fin (n + 1 - 1)) (k : ℕ) : ∀ a : ℕ → R,
    after (List.replicate k (i, (1 : ℤˣ)) : BraidWord (n + 1)) a = turn i (k : R) a := by
  induction k with
  | zero => intro a; rw [List.replicate_zero, after, turn_of_ht]; simp
  | succ k ih =>
    intro a
    rw [List.replicate_succ, after, ih]
    funext j
    have hs : sgn R ((i, 1) : Fin (n + 1 - 1) × ℤˣ) = 1 := by simp [sgn]
    simp only [hs]
    by_cases h : j = i + 1
    · subst h
      rw [turn_at, turn_at, turn_at, turn_ne (by omega), turn_ne (by omega)]; push_cast; ring
    · rw [turn_ne h, turn_ne h, turn_ne h]

theorem QQ_replicate (i : Fin (n + 1 - 1)) (k : ℕ) : ∀ a₁ a₂ a₃ a₄ : ℕ → R,
    QQ (List.replicate k (i, (1 : ℤˣ)) : BraidWord (n + 1)) a₁ a₂ a₃ a₄ = k * cross i a₁ a₂ a₃ a₄ := by
  induction k with
  | zero => intros; simp [QQ]
  | succ k ih =>
    intros
    have hs : sgn R ((i, 1) : Fin (n + 1 - 1) × ℤˣ) = 1 := by simp [sgn]
    rw [List.replicate_succ, QQ, ih]
    simp only [hs, cross_turn]; push_cast; ring

theorem after_conjW (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (k : ℕ) {a : ℕ → R}
    (h : (k : R) * ht g i a = 0) : after (conjW g i k) a = a := by
  rw [conjW, after_append, after_append, after_replicate, turn_of_ht _ h, after_winv]

theorem QQ_conjW (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (k : ℕ) {a₁ a₂ a₃ a₄ : ℕ → R}
    (h₁ : (k : R) * ht g i a₁ = 0) (h₂ : (k : R) * ht g i a₂ = 0) (h₃ : (k : R) * ht g i a₃ = 0)
    (h₄ : (k : R) * ht g i a₄ = 0) :
    QQ (conjW g i k) a₁ a₂ a₃ a₄ = k * cross i (after g a₁) (after g a₂) (after g a₃) (after g a₄) := by
  rw [conjW, QQ_append, QQ_append, QQ_replicate]
  simp only [after_replicate]
  rw [turn_of_ht _ h₁, turn_of_ht _ h₂, turn_of_ht _ h₃, turn_of_ht _ h₄, QQ_winv]
  ring

/-- A conjugate of a letter that fixes the four colourings does not change `Q`. -/
theorem QQ_conjW_one (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (w : BraidWord (n + 1))
    {a₁ a₂ a₃ a₄ : ℕ → R} (h₁ : ht g i a₁ = 0) (h₂ : ht g i a₂ = 0) (h₃ : ht g i a₃ = 0)
    (h₄ : ht g i a₄ = 0) : QQ (conjW g i 1 ++ w) a₁ a₂ a₃ a₄ = QQ w a₁ a₂ a₃ a₄ := by
  rw [QQ_append, QQ_conjW g i 1 (by simp [h₁]) (by simp [h₂]) (by simp [h₃]) (by simp [h₄]),
    after_conjW g i 1 (by simp [h₁]), after_conjW g i 1 (by simp [h₂]),
    after_conjW g i 1 (by simp [h₃]), after_conjW g i 1 (by simp [h₄])]
  have h : cross i (after g a₁) (after g a₂) (after g a₃) (after g a₄) = 0 := by
    have e₃ : after g a₃ i = after g a₃ (i + 2) := sub_eq_zero.1 h₃
    have e₄ : after g a₄ i = after g a₄ (i + 2) := sub_eq_zero.1 h₄
    simp only [cross, e₃, e₄]; ring
  rw [h]; ring

/-- The third power of a conjugate of a letter does not change `Q` modulo `3`. -/
theorem QQ_conjW_three (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (w : BraidWord (n + 1))
    (a₁ a₂ a₃ a₄ : ℕ → ZMod 3) : QQ (conjW g i 3 ++ w) a₁ a₂ a₃ a₄ = QQ w a₁ a₂ a₃ a₄ := by
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := rfl
  have h : ∀ a : ℕ → ZMod 3, ((3 : ℕ) : ZMod 3) * ht g i a = 0 := fun a => by rw [h3, zero_mul]
  rw [QQ_append, QQ_conjW g i 3 (h _) (h _) (h _) (h _), after_conjW g i 3 (h _),
    after_conjW g i 3 (h _), after_conjW g i 3 (h _), after_conjW g i 3 (h _), h3, zero_mul, zero_add]

/-! ### The Burau matrix of a conjugate -/

/-- The column vector of the conjugate `g σ_i g⁻¹`. -/
def vv (R : Type*) [CommRing R] (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) : Fin (n + 1) → R :=
  toR R (burauInt g) *ᵥ uv R (n + 1) i

/-- The row vector of the conjugate `g σ_i g⁻¹`. -/
def oo (R : Type*) [CommRing R] (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) : Fin (n + 1) → R :=
  dv R n i ᵥ* toR R (binv g)

theorem oo_col (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (a : ℕ → R) :
    oo R g i ⬝ᵥ col a = ht g i a := by
  rw [oo, ← Matrix.dotProduct_mulVec, binv_col, dv_dot (by have := i.2; omega)]
  simp only [col, ht]; ring

theorem kap_vv (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) (a : ℕ → R) :
    kap a (vv R g i) = -ht g i a := by
  rw [vv, kap_burau, kap_uv _ (by have := i.2; omega), ht]; ring

theorem burau_conjW (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) :
    toR R (burauInt (conjW g i 1)) = 1 + vecMulVec (vv R g i) (oo R g i) := by
  have h1 : burauInt (winv g) = binv g := by
    change bz (BraidWord.toBraid (winv g)) = _; rw [toBraid_winv]; rfl
  rw [conjW, burauInt_append', burauInt_append', h1, toR_mul, toR_mul]
  refine Matrix.mulVec_injective (funext fun z => ?_)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, List.replicate_one, burauInt_single',
    toR_bzl_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, mul_binv, Matrix.one_mulVec,
    Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, oo,
    ← Matrix.dotProduct_mulVec]
  ext k; simp [sgn, vv, mul_comm]

theorem after_oneR (w : BraidWord (n + 1)) : after w (oneR R) = oneR R := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [after, turn_oneR, ih]

theorem kap_oneR_vv (g : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) : kap (oneR R) (vv R g i) = 0 := by
  rw [kap_vv, ht, after_oneR, oneR_two, sub_self, neg_zero]

end JonesFitting
