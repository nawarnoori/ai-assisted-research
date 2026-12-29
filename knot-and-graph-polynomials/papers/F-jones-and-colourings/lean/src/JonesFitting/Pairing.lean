import JonesFitting.Curvature

/-!
# The second coefficient in terms of the tensor `Q`

The six pairs of indices out of `0, 1, 2, 3` are listed as `01, 02, 03, 12, 13, 23`. The complement of
the pair number `i` is the pair number `5 - i`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The first index of a pair. -/
def p1 : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The second index of a pair. -/
def p2 : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The sign of the permutation (pair, complement). -/
def ps (R : Type*) [CommRing R] : Fin 6 → R := ![1, -1, 1, 1, -1, 1]

/-- The sum over all pairs `I`, `J` of `ε_I ε_J P (I; J) Q (I'; J')`. -/
def pairing (P Q : Fin 6 → Fin 6 → R) : R :=
  ∑ i, ∑ j, ps R i * ps R j * (P i j * Q (Fin.rev i) (Fin.rev j))

theorem ps_rev (i : Fin 6) : ps R (Fin.rev i) = ps R i := by
  fin_cases i <;> rfl

theorem pairing_comm (P Q : Fin 6 → Fin 6 → R) : pairing P Q = pairing Q P := by
  rw [pairing, pairing, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, ps_rev, Fin.rev_rev]; ring

theorem pairing_add_left (P P' Q : Fin 6 → Fin 6 → R) :
    pairing (fun i j => P i j + P' i j) Q = pairing P Q + pairing P' Q := by
  simp only [pairing, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairing_smul_left (r : R) (P Q : Fin 6 → Fin 6 → R) :
    pairing (fun i j => r * P i j) Q = r * pairing P Q := by
  simp only [pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairing_add_right (P Q Q' : Fin 6 → Fin 6 → R) :
    pairing P (fun i j => Q i j + Q' i j) = pairing P Q + pairing P Q' := by
  rw [pairing_comm, pairing_add_left, pairing_comm Q, pairing_comm Q']

theorem pairing_smul_right (r : R) (P Q : Fin 6 → Fin 6 → R) :
    pairing P (fun i j => r * Q i j) = r * pairing P Q := by
  rw [pairing_comm, pairing_smul_left, pairing_comm Q]

/-- The six `2 × 2` minors of two rows of length four. -/
def mi (r s : Fin 4 → R) (i : Fin 6) : R := r (p1 i) * s (p2 i) - s (p1 i) * r (p2 i)

/-- The expansion of Laplace of a `4 × 4` determinant along the first two rows. -/
theorem det_laplace (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = ∑ i, ps R i * (mi (M 0) (M 1) i * mi (M 2) (M 3) (Fin.rev i)) := by
  have h6 : ∀ f : Fin 6 → R, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
    rw [Fin.sum_univ_six]
  have r0 : Fin.rev (0 : Fin 6) = 5 := rfl
  have r1 : Fin.rev (1 : Fin 6) = 4 := rfl
  have r2 : Fin.rev (2 : Fin 6) = 3 := rfl
  have r3 : Fin.rev (3 : Fin 6) = 2 := rfl
  have r4 : Fin.rev (4 : Fin 6) = 1 := rfl
  have r5 : Fin.rev (5 : Fin 6) = 0 := rfl
  rw [h6, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [r0, r1, r2, r3, r4, r5, Matrix.det_fin_three, Matrix.submatrix_apply, mi]
  change (-1 : R) ^ (0 + 0) * M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
      M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
    (-1 : R) ^ (0 + 1) * M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
      M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
    (-1 : R) ^ (0 + 2) * M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
      M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
    (-1 : R) ^ (0 + 3) * M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
      M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) =
    1 * ((M 0 0 * M 1 1 - M 1 0 * M 0 1) * (M 2 2 * M 3 3 - M 3 2 * M 2 3)) +
    -1 * ((M 0 0 * M 1 2 - M 1 0 * M 0 2) * (M 2 1 * M 3 3 - M 3 1 * M 2 3)) +
    1 * ((M 0 0 * M 1 3 - M 1 0 * M 0 3) * (M 2 1 * M 3 2 - M 3 1 * M 2 2)) +
    1 * ((M 0 1 * M 1 2 - M 1 1 * M 0 2) * (M 2 0 * M 3 3 - M 3 0 * M 2 3)) +
    -1 * ((M 0 1 * M 1 3 - M 1 1 * M 0 3) * (M 2 0 * M 3 2 - M 3 0 * M 2 2)) +
    1 * ((M 0 2 * M 1 3 - M 1 2 * M 0 3) * (M 2 0 * M 3 1 - M 3 0 * M 2 1))
  ring

theorem pairing_split (m n' m' n'' : Fin 6 → R) :
    pairing (fun i j => m i * n' j) (fun i j => m' i * n'' j) =
      (∑ i, ps R i * (m i * m' (Fin.rev i))) * ∑ j, ps R j * (n' j * n'' (Fin.rev j)) := by
  rw [pairing, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mi_self (r s : Fin 4 → R) : ∑ i, ps R i * (mi r s i * mi r s (Fin.rev i)) = 0 := by
  simp [Fin.sum_univ_succ, mi, p1, p2, ps, Fin.rev]
  ring

/-! ### The tensor on a basis and the sum over pairs of crossings -/

/-- The first factor of a crossing on four colourings: the values at the strand `k`. -/
def dif (a : Fin 4 → ℕ → R) (k : ℕ) : Fin 4 → R := fun j => a j (k + 1) - a j k

/-- The colours of the strand `k` in four colourings. -/
def colr (a : Fin 4 → ℕ → R) (k : ℕ) : Fin 4 → R := fun j => a j k + a j (k + 1)

theorem cross_eq (i : ℕ) (a : Fin 4 → ℕ → R) (I J : Fin 6) :
    cross i (a (p1 I)) (a (p2 I)) (a (p1 J)) (a (p2 J)) =
      mi (dif a i) (dif a (i + 1)) I * mi (colr a i) (colr a (i + 1)) J := by
  simp only [cross, mi, dif, colr]; ring

/-- The tensor `Q` on the pairs of four colourings. -/
def matQ (w : BraidWord (n + 1)) (a : Fin 4 → ℕ → R) (I J : Fin 6) : R :=
  QQ w (a (p1 I)) (a (p2 I)) (a (p1 J)) (a (p2 J))

/-- The sum over all pairs of crossings, the first one before the second one. -/
def TT : BraidWord (n + 1) → (Fin 4 → ℕ → R) → R
  | [], _ => 0
  | l :: w, a => TT w (fun j => turn l.1 (sgn R l) (a j)) + sgn R l *
      pairing (fun I J => mi (dif a l.1) (dif a (l.1 + 1)) I * mi (colr a l.1) (colr a (l.1 + 1)) J)
        (matQ w fun j => turn l.1 (sgn R l) (a j))

/-- Twice the sum over pairs of crossings is the square of `Q`. -/
theorem two_mul_TT (w : BraidWord (n + 1)) : ∀ a : Fin 4 → ℕ → R,
    2 * TT w a = pairing (matQ w a) (matQ w a) := by
  induction w with
  | nil => intro a; simp [TT, matQ, QQ, pairing]
  | cons l w ih =>
    intro a
    set P : Fin 6 → Fin 6 → R := fun I J =>
      mi (dif a l.1) (dif a (l.1 + 1)) I * mi (colr a l.1) (colr a (l.1 + 1)) J with hP
    set a' : Fin 4 → ℕ → R := fun j => turn l.1 (sgn R l) (a j) with ha'
    have h1 : matQ (l :: w) a = fun I J => sgn R l * P I J + matQ w a' I J := by
      funext I J
      rw [matQ, QQ, cross_eq]; rfl
    have h2 : pairing P P = 0 := by rw [hP, pairing_split, mi_self, zero_mul]
    rw [h1, pairing_add_left, pairing_add_right, pairing_add_right, pairing_smul_left,
      pairing_smul_left, pairing_smul_right, pairing_smul_right, h2, ← ih, pairing_comm _ P, TT]
    ring

/-! ### The value modulo `9` -/

/-- The conclusion of Lemma 16.1 of the paper: if the tensor is symmetric, satisfies the identity of
Bianchi modulo `9` and is alternating modulo `3`, the sum over the pairs of crossings is `-3 λ²`. -/
theorem pairing_nine (q r : Fin 6 → Fin 6 → ZMod 9) (hs : ∀ i j, q i j = q j i)
    (hb : q 0 5 + q 3 2 - q 1 4 = 0) (hr : ∀ i j, j ≠ Fin.rev i → q i j = 3 * r i j) (t : ZMod 9)
    (ht : q 3 2 = q 0 5 + 3 * t) : pairing q q = 2 * (-3 * q 0 5 ^ 2) := by
  have h9 : (9 : ZMod 9) = 0 := rfl
  have h1 : pairing q q = ∑ i, q i (Fin.rev i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (Fin.rev i)]
    · rw [ps_rev, Fin.rev_rev, hs (Fin.rev i) i]
      have : ps (ZMod 9) i * ps (ZMod 9) i = 1 := by fin_cases i <;> rfl
      linear_combination q i (Fin.rev i) ^ 2 * this
    · intro j _ hj
      rw [hr i j hj, hr (Fin.rev i) (Fin.rev j) (fun h => hj (by simpa using congrArg Fin.rev h))]
      linear_combination ps (ZMod 9) i * ps (ZMod 9) j * r i j * r (Fin.rev i) (Fin.rev j) * h9
    · simp
  rw [h1]
  have h2 : ∑ i, q i (Fin.rev i) ^ 2 =
      q 0 5 ^ 2 + (q 1 4 ^ 2 + (q 2 3 ^ 2 + (q 3 2 ^ 2 + (q 4 1 ^ 2 + q 5 0 ^ 2)))) := by
    simp [Fin.sum_univ_succ, Fin.rev]
  rw [h2, hs 2 3, hs 4 1, hs 5 0]
  have h14 : q 1 4 = 2 * q 0 5 + 3 * t := by linear_combination -hb + ht
  rw [h14, ht]
  linear_combination (2 * q 0 5 ^ 2 + 4 * q 0 5 * t + 4 * t ^ 2) * h9

end JonesFitting
