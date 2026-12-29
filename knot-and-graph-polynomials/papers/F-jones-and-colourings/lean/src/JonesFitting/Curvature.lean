import JonesFitting.Final

/-!
# The tensor `Q` of a braid word and its symmetries

A colouring of the strands is described by its region colours `a 0, a 1, a 2, …`: the colour of the
strand `k` (counted from `0`) is `a k + a (k + 1)`. For a braid word the tensor `Q` is a sum with one
term for each crossing. On colourings that the braid fixes it has the symmetries of a curvature
tensor. The proofs follow Lemma 11.2 of the paper, but they work for every number of strands and
for colourings of which the alternating sum need not be zero.
-/

set_option autoImplicit false

namespace JonesFitting

open TauCeti TauCeti.KnotTheory

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The term of a crossing of the strands `i`, `i + 1`. The first factor is
`det (a₁ i - a₁ (i+1), a₁ (i+1) - a₁ (i+2); a₂ i - a₂ (i+1), a₂ (i+1) - a₂ (i+2))`, the second one is the
determinant of the colours of `a₃`, `a₄` on the two strands. -/
def cross (i : ℕ) (a₁ a₂ a₃ a₄ : ℕ → R) : R :=
  ((a₁ i - a₁ (i + 1)) * (a₂ (i + 1) - a₂ (i + 2)) -
    (a₁ (i + 1) - a₁ (i + 2)) * (a₂ i - a₂ (i + 1))) *
  ((a₃ i + a₃ (i + 1)) * (a₄ (i + 1) + a₄ (i + 2)) -
    (a₃ (i + 1) + a₃ (i + 2)) * (a₄ i + a₄ (i + 1)))

/-- The change of the region colours at a crossing: only the colour of the region between the two
strands changes. This is the action of the inverse of the letter `σ_i ^ e`. -/
def turn (i : ℕ) (e : R) (a : ℕ → R) : ℕ → R :=
  fun k => if k = i + 1 then a (i + 1) - e * (a i - a (i + 2)) else a k

theorem turn_at (i : ℕ) (e : R) (a : ℕ → R) :
    turn i e a (i + 1) = a (i + 1) - e * (a i - a (i + 2)) := by simp [turn]

theorem turn_ne {i k : ℕ} (h : k ≠ i + 1) (e : R) (a : ℕ → R) : turn i e a k = a k := by
  simp [turn, h]

/-- The sign of a letter. -/
def sgn (R : Type*) [CommRing R] (l : Fin (n + 1 - 1) × ℤˣ) : R := ((l.2 : ℤ) : R)

/-- The region colours after a word, read from the left. This is the action of the inverse braid. -/
def after : BraidWord (n + 1) → (ℕ → R) → ℕ → R
  | [], a => a
  | l :: w, a => after w (turn l.1 (sgn R l) a)

/-- The tensor `Q` of a braid word: the sum over all crossings of the sign times `cross`, with the
region colours at the level of the crossing. -/
def QQ : BraidWord (n + 1) → (ℕ → R) → (ℕ → R) → (ℕ → R) → (ℕ → R) → R
  | [], _, _, _, _ => 0
  | l :: w, a₁, a₂, a₃, a₄ => sgn R l * cross l.1 a₁ a₂ a₃ a₄ +
      QQ w (turn l.1 (sgn R l) a₁) (turn l.1 (sgn R l) a₂) (turn l.1 (sgn R l) a₃)
        (turn l.1 (sgn R l) a₄)

/-! ### Linearity -/

theorem QQ_swap_left (w : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ a₄ : ℕ → R,
    QQ w a₂ a₁ a₃ a₄ = -QQ w a₁ a₂ a₃ a₄ := by
  induction w with
  | nil => intros; simp [QQ]
  | cons l w ih => intros; rw [QQ, QQ, ih]; simp only [cross]; ring

theorem QQ_swap_right (w : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ a₄ : ℕ → R,
    QQ w a₁ a₂ a₄ a₃ = -QQ w a₁ a₂ a₃ a₄ := by
  induction w with
  | nil => intros; simp [QQ]
  | cons l w ih => intros; rw [QQ, QQ, ih]; simp only [cross]; ring

theorem turn_add_smul (i : ℕ) (e r : R) (a b : ℕ → R) :
    turn i e (fun k => a k + r * b k) = fun k => turn i e a k + r * turn i e b k := by
  funext k; simp only [turn]; split_ifs <;> ring

theorem QQ_add_right (w : BraidWord (n + 1)) : ∀ (r : R) (a₁ a₂ a₃ a₄ b : ℕ → R),
    QQ w a₁ a₂ a₃ (fun k => a₄ k + r * b k) = QQ w a₁ a₂ a₃ a₄ + r * QQ w a₁ a₂ a₃ b := by
  induction w with
  | nil => intros; simp [QQ]
  | cons l w ih => intros; rw [QQ, QQ, QQ, turn_add_smul, ih]; simp only [cross]; ring

theorem QQ_add_left (w : BraidWord (n + 1)) : ∀ (r : R) (a₁ a₂ a₃ a₄ b : ℕ → R),
    QQ w a₁ (fun k => a₂ k + r * b k) a₃ a₄ = QQ w a₁ a₂ a₃ a₄ + r * QQ w a₁ b a₃ a₄ := by
  induction w with
  | nil => intros; simp [QQ]
  | cons l w ih => intros; rw [QQ, QQ, QQ, turn_add_smul, ih]; simp only [cross]; ring

theorem QQ_append (u w : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ a₄ : ℕ → R,
    QQ (u ++ w) a₁ a₂ a₃ a₄ = QQ u a₁ a₂ a₃ a₄ +
      QQ w (after u a₁) (after u a₂) (after u a₃) (after u a₄) := by
  induction u with
  | nil => intros; simp [QQ, after]
  | cons l u ih => intros; rw [List.cons_append, QQ, QQ, ih]; simp only [after]; ring

theorem after_append (u w : BraidWord (n + 1)) : ∀ a : ℕ → R, after (u ++ w) a = after w (after u a) := by
  induction u with
  | nil => intros; rfl
  | cons l u ih => intro a; rw [List.cons_append, after, after, ih]

/-! ### The exchange of the two pairs of arguments -/

/-- The function `[a_k, a_{k+1}]` of two colourings. -/
def gg2 (a b : ℕ → R) (k : ℕ) : R := a k * b (k + 1) - a (k + 1) * b k

/-- The sum of `gg2` over the regions before `k`. -/
def GG (a b : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => GG a b k + gg2 a b k

/-- The function `Z` in part (a). -/
def ZA (a₁ a₂ a₃ a₄ : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => ZA a₁ a₂ a₃ a₄ k + (GG a₁ a₂ k * gg2 a₃ a₄ k - gg2 a₁ a₂ k * GG a₃ a₄ k)

theorem gg2_turn_ne {i k : ℕ} (h : k ≠ i) (h' : k ≠ i + 1) (e : R) (a b : ℕ → R) :
    gg2 (turn i e a) (turn i e b) k = gg2 a b k := by
  rw [gg2, gg2, turn_ne h', turn_ne h', turn_ne (by omega), turn_ne (by omega)]

theorem gg2_turn_self (i : ℕ) (e : R) (a b : ℕ → R) :
    gg2 (turn i e a) (turn i e b) i = gg2 a b i + e * (a i * b (i + 2) - a (i + 2) * b i) := by
  rw [gg2, gg2, turn_at, turn_at, turn_ne (by omega), turn_ne (by omega)]; ring

theorem gg2_turn_succ (i : ℕ) (e : R) (a b : ℕ → R) :
    gg2 (turn i e a) (turn i e b) (i + 1) =
      gg2 a b (i + 1) - e * (a i * b (i + 2) - a (i + 2) * b i) := by
  rw [gg2, gg2, turn_at, turn_at, turn_ne (by omega), turn_ne (by omega)]; ring

theorem GG_turn_le (i : ℕ) (e : R) (a b : ℕ → R) : ∀ k ≤ i,
    GG (turn i e a) (turn i e b) k = GG a b k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h; rw [GG, GG, ih (by omega), gg2_turn_ne (by omega) (by omega)]

theorem GG_turn_ge (i : ℕ) (e : R) (a b : ℕ → R) (m : ℕ) :
    GG (turn i e a) (turn i e b) (i + 2 + m) = GG a b (i + 2 + m) := by
  induction m with
  | zero =>
    rw [add_zero, GG, GG, GG, GG, GG_turn_le i e a b i le_rfl, gg2_turn_self, gg2_turn_succ]; ring
  | succ m ih =>
    rw [← add_assoc, GG, GG, ih, gg2_turn_ne (by omega) (by omega)]

theorem ZA_turn_le (i : ℕ) (e : R) (a₁ a₂ a₃ a₄ : ℕ → R) : ∀ k ≤ i,
    ZA (turn i e a₁) (turn i e a₂) (turn i e a₃) (turn i e a₄) k = ZA a₁ a₂ a₃ a₄ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [ZA, ZA, ih (by omega), gg2_turn_ne (by omega) (by omega), gg2_turn_ne (by omega) (by omega),
      GG_turn_le _ _ _ _ _ (by omega), GG_turn_le _ _ _ _ _ (by omega)]

theorem ZA_turn (i : ℕ) (e : R) (a₁ a₂ a₃ a₄ : ℕ → R) (m : ℕ) :
    e * (cross i a₁ a₂ a₃ a₄ - cross i a₃ a₄ a₁ a₂) =
      -2 * (ZA (turn i e a₁) (turn i e a₂) (turn i e a₃) (turn i e a₄) (i + 2 + m) -
        ZA a₁ a₂ a₃ a₄ (i + 2 + m)) := by
  induction m with
  | zero =>
    simp only [add_zero, ZA, GG, ZA_turn_le i e a₁ a₂ a₃ a₄ i le_rfl, gg2_turn_self, gg2_turn_succ,
      GG_turn_le i e _ _ i le_rfl]
    simp only [cross, gg2]
    ring
  | succ m ih =>
    rw [ih, ← add_assoc, ZA, ZA, GG_turn_ge, GG_turn_ge, gg2_turn_ne (by omega) (by omega),
      gg2_turn_ne (by omega) (by omega)]
    ring

/-- The skew part of `Q` under the exchange of the two pairs is a coboundary. -/
theorem QQ_exchange (w : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ a₄ : ℕ → R,
    QQ w a₁ a₂ a₃ a₄ - QQ w a₃ a₄ a₁ a₂ =
      -2 * (ZA (after w a₁) (after w a₂) (after w a₃) (after w a₄) (n + 1) -
        ZA a₁ a₂ a₃ a₄ (n + 1)) := by
  induction w with
  | nil => intros; simp [QQ, after]
  | cons l w ih =>
    intro a₁ a₂ a₃ a₄
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show (l.1 : ℕ) + 2 ≤ n + 1 by have := l.1.2; omega)
    have h1 := ZA_turn l.1 (sgn R l) a₁ a₂ a₃ a₄ m
    have h2 := ih (turn l.1 (sgn R l) a₁) (turn l.1 (sgn R l) a₂) (turn l.1 (sgn R l) a₃)
      (turn l.1 (sgn R l) a₄)
    rw [← hm] at h1
    simp only [QQ, after]
    linear_combination h1 + h2

/-- Part (a): on fixed colourings `Q` does not change if the two pairs are exchanged. -/
theorem QQ_symm (w : BraidWord (n + 1)) {a₁ a₂ a₃ a₄ : ℕ → R} (h₁ : after w a₁ = a₁)
    (h₂ : after w a₂ = a₂) (h₃ : after w a₃ = a₃) (h₄ : after w a₄ = a₄) :
    QQ w a₁ a₂ a₃ a₄ = QQ w a₃ a₄ a₁ a₂ := by
  have := QQ_exchange w a₁ a₂ a₃ a₄
  rw [h₁, h₂, h₃, h₄, sub_self, mul_zero] at this
  exact sub_eq_zero.1 this

/-! ### The identity of Bianchi -/

/-- The symmetric part of `Q` satisfies the identity of Bianchi for all colourings. -/
theorem QQ_bianchi_sym (w : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ a₄ : ℕ → R,
    (QQ w a₁ a₂ a₃ a₄ + QQ w a₃ a₄ a₁ a₂) + (QQ w a₂ a₃ a₁ a₄ + QQ w a₁ a₄ a₂ a₃) +
      (QQ w a₃ a₁ a₂ a₄ + QQ w a₂ a₄ a₃ a₁) = 0 := by
  induction w with
  | nil => intros; simp [QQ]
  | cons l w ih =>
    intro a₁ a₂ a₃ a₄
    have h := ih (turn l.1 (sgn R l) a₁) (turn l.1 (sgn R l) a₂) (turn l.1 (sgn R l) a₃)
      (turn l.1 (sgn R l) a₄)
    simp only [QQ]
    linear_combination (norm := (simp only [cross]; ring)) h

/-- Part (b): on fixed colourings twice the cyclic sum of Bianchi is zero. -/
theorem QQ_bianchi (w : BraidWord (n + 1)) {a₁ a₂ a₃ a₄ : ℕ → R} (h₁ : after w a₁ = a₁)
    (h₂ : after w a₂ = a₂) (h₃ : after w a₃ = a₃) (h₄ : after w a₄ = a₄) :
    2 * (QQ w a₁ a₂ a₃ a₄ + QQ w a₂ a₃ a₁ a₄ + QQ w a₃ a₁ a₂ a₄) = 0 := by
  have h := QQ_bianchi_sym w a₁ a₂ a₃ a₄
  rw [QQ_symm w h₃ h₄ h₁ h₂, QQ_symm w h₁ h₄ h₂ h₃, QQ_symm w h₂ h₄ h₃ h₁] at h
  linear_combination h

/-! ### Constant colourings -/

/-- The region colours of the constant colouring `1`. -/
def oneR (R : Type*) [CommRing R] : ℕ → R := fun k => if k % 2 = 1 then 1 else 0

theorem oneR_two (k : ℕ) : oneR R (k + 2) = oneR R k := by simp [oneR]

theorem oneR_succ (k : ℕ) : oneR R k + oneR R (k + 1) = 1 := by
  simp only [oneR]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]

theorem turn_oneR (i : ℕ) (e : R) : turn i e (oneR R) = oneR R := by
  funext k
  by_cases h : k = i + 1
  · subst h; rw [turn_at, oneR_two]; ring
  · rw [turn_ne h]

/-- The function `Z₁` in part (c). -/
def ZB (a₁ a₂ a₃ : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => ZB a₁ a₂ a₃ k + gg2 a₁ a₂ k * (a₃ k + a₃ (k + 1))

theorem ZB_turn_le (i : ℕ) (e : R) (a₁ a₂ a₃ : ℕ → R) : ∀ k ≤ i,
    ZB (turn i e a₁) (turn i e a₂) (turn i e a₃) k = ZB a₁ a₂ a₃ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [ZB, ZB, ih (by omega), gg2_turn_ne (by omega) (by omega), turn_ne (by omega),
      turn_ne (by omega)]

theorem ZB_turn (i : ℕ) (e : R) (a₁ a₂ a₃ : ℕ → R) (m : ℕ) :
    e * cross i a₁ a₂ a₃ (oneR R) =
      -(ZB (turn i e a₁) (turn i e a₂) (turn i e a₃) (i + 2 + m) - ZB a₁ a₂ a₃ (i + 2 + m)) := by
  induction m with
  | zero =>
    have h1 := oneR_succ (R := R) i
    have h2 := oneR_succ (R := R) (i + 1)
    simp only [add_zero, ZB, ZB_turn_le i e a₁ a₂ a₃ i le_rfl, gg2_turn_self, gg2_turn_succ, turn_at,
      turn_ne (show i ≠ i + 1 by omega), turn_ne (show i + 1 + 1 ≠ i + 1 by omega)]
    simp only [cross, h1, h2]
    simp only [gg2]
    ring
  | succ m ih =>
    rw [ih, ← add_assoc, ZB, ZB, gg2_turn_ne (by omega) (by omega), turn_ne (by omega),
      turn_ne (by omega)]
    ring

theorem QQ_one_eq (w : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ : ℕ → R,
    QQ w a₁ a₂ a₃ (oneR R) =
      -(ZB (after w a₁) (after w a₂) (after w a₃) (n + 1) - ZB a₁ a₂ a₃ (n + 1)) := by
  induction w with
  | nil => intros; simp [QQ, after]
  | cons l w ih =>
    intro a₁ a₂ a₃
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show (l.1 : ℕ) + 2 ≤ n + 1 by have := l.1.2; omega)
    have h1 := ZB_turn l.1 (sgn R l) a₁ a₂ a₃ m
    have h2 := ih (turn l.1 (sgn R l) a₁) (turn l.1 (sgn R l) a₂) (turn l.1 (sgn R l) a₃)
    rw [← hm] at h1
    simp only [QQ, after, turn_oneR]
    linear_combination h1 + h2

/-- Part (c): a constant colouring in the last place gives zero. -/
theorem QQ_one (w : BraidWord (n + 1)) {a₁ a₂ a₃ : ℕ → R} (h₁ : after w a₁ = a₁)
    (h₂ : after w a₂ = a₂) (h₃ : after w a₃ = a₃) : QQ w a₁ a₂ a₃ (oneR R) = 0 := by
  rw [QQ_one_eq, h₁, h₂, h₃, sub_self, neg_zero]

end JonesFitting
