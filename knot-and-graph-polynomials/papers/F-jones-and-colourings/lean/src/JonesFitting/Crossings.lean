import JonesFitting.Perturb

/-!
# Sums over one or two crossings

`Gs K w X` is the sum over all choices of `K` crossings of the word `w` of the product of their signs
and of the determinant in which the Burau matrices of the chosen crossings are replaced by the matrix
that erases the two strands. For `K = 1` it is given by the tensor `Q` (Lemma 15.1 (a) of the paper), for
`K = 2` by the sum `TT` over pairs of crossings (Lemma 15.1 (b)).
-/

open Matrix Finset TauCeti TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix that erases the strands `i` and `i + 1`. -/
def ZZ (R : Type*) [CommRing R] (n i : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  diagonal fun k => if (k : ℕ) = i ∨ (k : ℕ) = i + 1 then 0 else 1

/-- The sum over all choices of `K` crossings. -/
def Gs : ℕ → BraidWord (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) R → R
  | 0, w, X => (MM (X * toR R (burauInt w))).det
  | _ + 1, [], _ => 0
  | K + 1, l :: w, X => Gs (K + 1) w (X * toR R (bzl l)) + sgn R l * Gs K w (X * ZZ R n l.1)

/-- The number of the strand `i + s` for `s = 0, 1`. -/
def idx (l : Fin (n + 1 - 1) × ℤˣ) (s : Fin 2) : Fin (n + 1) :=
  ⟨l.1 + s, by have := l.1.2; have := s.2; omega⟩

/-- The two columns of the Burau matrix of the prefix that belong to a crossing. -/
def Uc (R : Type*) [CommRing R] (u : BraidWord (n + 1)) (l : Fin (n + 1 - 1) × ℤˣ) :
    Matrix (Fin (n + 1)) (Fin 2) R := Matrix.of fun k s => toR R (burauInt u) k (idx l s)

/-- The two rows of the inverse Burau matrix of the prefix that belong to a crossing. -/
def Vc (R : Type*) [CommRing R] (u : BraidWord (n + 1)) (l : Fin (n + 1 - 1) × ℤˣ) :
    Matrix (Fin 2) (Fin (n + 1)) R := Matrix.of fun s k => toR R (binv u) (idx l s) k

theorem ZZ_mul_bzl (l : Fin (n + 1 - 1) × ℤˣ) : ZZ R n l.1 * toR R (bzl l) = ZZ R n l.1 := by
  refine Matrix.mulVec_injective (funext fun z => ?_)
  rw [← Matrix.mulVec_mulVec, toR_bzl_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  have : ZZ R n l.1 *ᵥ uv R (n + 1) l.1 = 0 := by
    ext k
    rw [ZZ, mulVec_diagonal]
    by_cases h : (k : ℕ) = l.1 ∨ (k : ℕ) = l.1 + 1 <;> simp [uv, h]
  rw [this, smul_zero, add_zero]

theorem Uc_mul_Vc (u : BraidWord (n + 1)) (l : Fin (n + 1 - 1) × ℤˣ) :
    Uc R u l * Vc R u l = toR R (burauInt u) * (1 - ZZ R n l.1) * toR R (binv u) := by
  ext i j
  have h : (1 - ZZ R n l.1) = diagonal fun k : Fin (n + 1) =>
      if (k : ℕ) = l.1 ∨ (k : ℕ) = l.1 + 1 then (1 : R) else 0 := by
    rw [ZZ, ← diagonal_one, diagonal_sub]
    congr 1; funext k; split_ifs <;> simp
  rw [h, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [mul_diagonal, Uc, Vc, of_apply]
  have h01 : idx l 0 ≠ idx l 1 := by
    intro h; have := congrArg Fin.val h; simp [idx] at this
  rw [← Finset.sum_subset (Finset.subset_univ {idx l 0, idx l 1}), Finset.sum_pair h01]
  · simp [idx]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [ite_eq_right, mul_zero, zero_mul]
    rintro (h | h)
    · exact hk.1 (Fin.ext (by simp [idx, h]))
    · exact hk.2 (Fin.ext (by simp [idx, h]))

theorem burauInt_append' (u v : BraidWord (n + 1)) : burauInt (u ++ v) = burauInt u * burauInt v := by
  induction u with
  | nil => rw [burauInt_nil, one_mul]; rfl
  | cons l u ih => rw [List.cons_append, burauInt_cons, ih, burauInt_cons, mul_assoc]

theorem burauInt_single' (l : Fin (n + 1 - 1) × ℤˣ) : burauInt ([l] : BraidWord (n + 1)) = bzl l := by
  rw [burauInt_cons, burauInt_nil, mul_one]

/-- Erasing the strands of one crossing is a perturbation of rank two. -/
theorem cut_eq (u : BraidWord (n + 1)) (l : Fin (n + 1 - 1) × ℤˣ) (w : BraidWord (n + 1)) :
    toR R (burauInt u) * ZZ R n l.1 =
      (1 - Uc R u l * Vc R u l) * toR R (burauInt (u ++ [l])) := by
  rw [Uc_mul_Vc, burauInt_append', burauInt_single', toR_mul, sub_mul, one_mul, mul_assoc,
    ← mul_assoc (toR R (binv u)), binv_mul, one_mul, mul_assoc, sub_mul, one_mul, ZZ_mul_bzl,
    mul_sub, sub_sub_cancel]

theorem KK_mul_Uc {ι : Type*} (a : ι → ℕ → R) (u : BraidWord (n + 1)) (l : Fin (n + 1 - 1) × ℤˣ)
    (j : ι) (s : Fin 2) : (KK n a * Uc R u l) j s =
      after u (a j) (l.1 + s + 1) - after u (a j) (l.1 + s) := by
  have h := kap_burau u (a j) (Pi.single (idx l s) 1)
  rw [kap_single] at h
  rw [KK_mul_apply]
  refine Eq.trans ?_ h
  congr 1
  ext k; simp [Uc]

theorem Vc_mul_YY {ι : Type*} (a : ι → ℕ → R) (u : BraidWord (n + 1)) (l : Fin (n + 1 - 1) × ℤˣ)
    (j : ι) (s : Fin 2) : (Vc R u l * YY n a) s j =
      after u (a j) (l.1 + s) + after u (a j) (l.1 + s + 1) :=
  congrFun (binv_col u (a j)) (idx l s)

theorem after_snoc (u : BraidWord (n + 1)) (l : Fin (n + 1 - 1) × ℤˣ) (a : ℕ → R) :
    after (u ++ [l]) a = turn l.1 (sgn R l) (after u a) := by rw [after_append]; rfl

/-! ### One crossing -/

/-- The sum over one crossing is a constant times the tensor `Q` on two colourings. -/
theorem Gs_one {W : BraidWord (n + 1)} (a : Fin 2 → ℕ → R) (c₁ c₂ : R)
    (hE : ∀ (U : Matrix (Fin (n + 1)) (Fin 2) R) (Ψ : Matrix (Fin 2) (Fin (n + 1)) R),
      (MM ((1 - U * Ψ) * toR R (burauInt W))).det * c₁ =
        c₂ * ((KK n a * U).det * (Ψ * YY n a).det)) (w : BraidWord (n + 1)) :
    ∀ u : BraidWord (n + 1), u ++ w = W → Gs 1 w (toR R (burauInt u)) * c₁ =
      c₂ * QQ w (after u (a 0)) (after u (a 1)) (after u (a 0)) (after u (a 1)) := by
  induction w with
  | nil => intro u _; simp [Gs, QQ]
  | cons l w ih =>
    intro u hu
    have hu' : (u ++ [l]) ++ w = W := by rw [← hu]; simp
    have h1 := ih (u ++ [l]) hu'
    have h2 := hE (Uc R u l) (Vc R u l)
    rw [← hu', burauInt_append', toR_mul, ← mul_assoc, ← cut_eq u l w, Matrix.det_fin_two,
      Matrix.det_fin_two] at h2
    simp only [KK_mul_Uc, Vc_mul_YY] at h2
    rw [Gs, ← toR_mul, ← burauInt_single' l, ← burauInt_append', add_mul, h1, QQ, Gs]
    simp only [after_snoc]
    simp only [Fin.val_zero, Fin.val_one, add_zero] at h2
    rw [mul_assoc, h2]
    simp only [cross, show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ => rfl]
    ring

/-! ### Two crossings -/

theorem det_rows (U : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₂ r₃ : Fin 4 → R) (x y z t : R)
    (h0 : U 0 = r₀ - x • r₂ - y • r₃) (h1 : U 1 = r₁ - z • r₂ - t • r₃) (h2 : U 2 = r₂)
    (h3 : U 3 = r₃) : U.det = ∑ i, ps R i * (mi r₀ r₁ i * mi r₂ r₃ (Fin.rev i)) := by
  have e : ∀ s₀ s₁ s₂ s₃ : Fin 4 → R, ∑ i, ps R i * (mi s₀ s₁ i * mi s₂ s₃ (Fin.rev i)) =
      (Matrix.of ![s₀, s₁, s₂, s₃]).det := fun s₀ s₁ s₂ s₃ =>
    (det_laplace (Matrix.of ![s₀, s₁, s₂, s₃])).symm
  rw [e, det_laplace, h0, h1, h2, h3]
  rw [e]
  have k1 := Matrix.det_updateRow_add_smul_self (Matrix.of ![r₀ - x • r₂ - y • r₃, r₁ - z • r₂ - t • r₃, r₂, r₃])
    (show (0 : Fin 4) ≠ 2 by decide) x
  have k2 := Matrix.det_updateRow_add_smul_self (Matrix.of ![r₀ - y • r₃, r₁ - z • r₂ - t • r₃, r₂, r₃])
    (show (0 : Fin 4) ≠ 3 by decide) y
  have k3 := Matrix.det_updateRow_add_smul_self (Matrix.of ![r₀, r₁ - z • r₂ - t • r₃, r₂, r₃])
    (show (1 : Fin 4) ≠ 2 by decide) z
  have k4 := Matrix.det_updateRow_add_smul_self (Matrix.of ![r₀, r₁ - t • r₃, r₂, r₃])
    (show (1 : Fin 4) ≠ 3 by decide) t
  refine k1.symm.trans (Eq.trans ?_ (k2.symm.trans (Eq.trans ?_ (k3.symm.trans (Eq.trans ?_
    (k4.symm.trans ?_)))))) <;>
  · congr 1
    ext i j
    fin_cases i <;> simp [updateRow_apply] <;> try ring

/-- The sum over a second crossing. The first crossing is replaced by any perturbation of rank two. -/
theorem Gs_one_cut {W : BraidWord (n + 1)} (a : Fin 4 → ℕ → R) (c₁ c₂ : R)
    (hE : ∀ (U : Matrix (Fin (n + 1)) (Fin 4) R) (Ψ : Matrix (Fin 4) (Fin (n + 1)) R),
      (MM ((1 - U * Ψ) * toR R (burauInt W))).det * c₁ =
        c₂ * ((KK n a * U).det * (Ψ * YY n a).det)) (U₁ : Matrix (Fin (n + 1)) (Fin 2) R)
    (Ψ₁ : Matrix (Fin 2) (Fin (n + 1)) R) (w : BraidWord (n + 1)) :
    ∀ u : BraidWord (n + 1), u ++ w = W → Gs 1 w ((1 - U₁ * Ψ₁) * toR R (burauInt u)) * c₁ =
      c₂ * pairing (fun I J => mi (fun j => (KK n a * U₁) j 0) (fun j => (KK n a * U₁) j 1) I *
        mi (fun j => (Ψ₁ * YY n a) 0 j) (fun j => (Ψ₁ * YY n a) 1 j) J)
        (matQ w fun j => after u (a j)) := by
  induction w with
  | nil => intro u _; simp [Gs, matQ, QQ, pairing]
  | cons l w ih =>
    intro u hu
    have hu' : (u ++ [l]) ++ w = W := by rw [← hu]; simp
    have h1 := ih (u ++ [l]) hu'
    set U₂ := Uc R u l with hU₂
    set Ψ₂ := Vc R u l with hΨ₂
    set c := Ψ₁ * U₂ with hc
    -- the two perturbations of rank two together
    let U : Matrix (Fin (n + 1)) (Fin 4) R := Matrix.of fun k => ![U₁ k 0, U₁ k 1, U₂ k 0, U₂ k 1]
    let Ψ : Matrix (Fin 4) (Fin (n + 1)) R :=
      Matrix.of ![Ψ₁ 0 - c 0 0 • Ψ₂ 0 - c 0 1 • Ψ₂ 1, Ψ₁ 1 - c 1 0 • Ψ₂ 0 - c 1 1 • Ψ₂ 1, Ψ₂ 0, Ψ₂ 1]
    have hUΨ : (1 - U₁ * Ψ₁) * (1 - U₂ * Ψ₂) = 1 - U * Ψ := by
      have e1 : (1 - U₁ * Ψ₁) * (1 - U₂ * Ψ₂) = 1 - U₁ * Ψ₁ - U₂ * Ψ₂ + U₁ * (c * Ψ₂) := by
        rw [hc]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      rw [e1]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_four, U, Ψ, of_apply]
      simp
      ring
    have h2 := hE U Ψ
    have hK : (KK n a * U).det = ∑ i, ps R i * (mi (fun j => (KK n a * U₁) j 0)
        (fun j => (KK n a * U₁) j 1) i * mi (fun j => (KK n a * U₂) j 0)
        (fun j => (KK n a * U₂) j 1) (Fin.rev i)) := by
      rw [← det_transpose, det_laplace]; rfl
    have hY : (Ψ * YY n a).det = ∑ i, ps R i * (mi (fun j => (Ψ₁ * YY n a) 0 j)
        (fun j => (Ψ₁ * YY n a) 1 j) i * mi (fun j => (Ψ₂ * YY n a) 0 j)
        (fun j => (Ψ₂ * YY n a) 1 j) (Fin.rev i)) := by
      refine det_rows _ _ _ _ _ (c 0 0) (c 0 1) (c 1 0) (c 1 1) ?_ ?_ rfl rfl <;>
      · ext j
        simp only [Matrix.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Ψ]; ring
    rw [hK, hY, ← pairing_split, ← hUΨ, ← hu', burauInt_append', toR_mul, ← mul_assoc,
      mul_assoc (1 - U₁ * Ψ₁), ← cut_eq u l w] at h2
    rw [Gs, mul_assoc (1 - U₁ * Ψ₁), ← toR_mul, ← burauInt_single' l, ← burauInt_append', add_mul, h1, Gs,
      mul_assoc (sgn R l), mul_assoc (1 - U₁ * Ψ₁) _ (ZZ R n l.1), h2]
    have h3 : matQ (l :: w) (fun j => after u (a j)) = fun I J => sgn R l *
        (mi (fun j => (KK n a * U₂) j 0) (fun j => (KK n a * U₂) j 1) I *
          mi (fun j => (Ψ₂ * YY n a) 0 j) (fun j => (Ψ₂ * YY n a) 1 j) J) +
        matQ w (fun j => after (u ++ [l]) (a j)) I J := by
      funext I J
      simp only [matQ, QQ, after_snoc, cross_eq _ (fun j => after u (a j)), hU₂, hΨ₂, KK_mul_Uc,
        Vc_mul_YY]
      rfl
    rw [h3, pairing_add_right, pairing_smul_right]
    ring

/-- The sum over two crossings is a constant times `TT`. -/
theorem Gs_two {W : BraidWord (n + 1)} (a : Fin 4 → ℕ → R) (c₁ c₂ : R)
    (hE : ∀ (U : Matrix (Fin (n + 1)) (Fin 4) R) (Ψ : Matrix (Fin 4) (Fin (n + 1)) R),
      (MM ((1 - U * Ψ) * toR R (burauInt W))).det * c₁ =
        c₂ * ((KK n a * U).det * (Ψ * YY n a).det)) (w : BraidWord (n + 1)) :
    ∀ u : BraidWord (n + 1), u ++ w = W → Gs 2 w (toR R (burauInt u)) * c₁ =
      c₂ * TT w (fun j => after u (a j)) := by
  induction w with
  | nil => intro u _; simp [Gs, TT]
  | cons l w ih =>
    intro u hu
    have hu' : (u ++ [l]) ++ w = W := by rw [← hu]; simp
    have h1 := ih (u ++ [l]) hu'
    have h2 := Gs_one_cut a c₁ c₂ hE (Uc R u l) (Vc R u l) w (u ++ [l]) hu'
    rw [← cut_eq u l w] at h2
    rw [Gs, ← toR_mul, ← burauInt_single' l, ← burauInt_append', add_mul, h1, mul_assoc, h2, TT]
    simp only [after_snoc, KK_mul_Uc, Vc_mul_YY]
    have h3 : (fun I J => mi (fun j => after u (a j) (l.1 + (0 : Fin 2) + 1) - after u (a j) (l.1 + (0 : Fin 2)))
        (fun j => after u (a j) (l.1 + (1 : Fin 2) + 1) - after u (a j) (l.1 + (1 : Fin 2))) I *
        mi (fun j => after u (a j) (l.1 + (0 : Fin 2)) + after u (a j) (l.1 + (0 : Fin 2) + 1))
        (fun j => after u (a j) (l.1 + (1 : Fin 2)) + after u (a j) (l.1 + (1 : Fin 2) + 1)) J) =
        fun I J => mi (dif (fun j => after u (a j)) l.1) (dif (fun j => after u (a j)) (l.1 + 1)) I *
          mi (colr (fun j => after u (a j)) l.1) (colr (fun j => after u (a j)) (l.1 + 1)) J := rfl
    rw [h3]
    ring

end JonesFitting
