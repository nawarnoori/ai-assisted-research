import JonesFitting.Split

/-!
# Corrections of rank `ν + 1` of a matrix with a kernel of rank `ν`

The determinant of such a correction is a sum over the pairs `(p, q)`: one form `ψ_p` and one vector
`f_q` are removed, and the weight is an entry of a matrix that contains the Green's function of the
singular matrix (`det_green`).
-/

open Matrix Finset

namespace JonesFitting

variable {ν : ℕ}

/-- The determinant of `[u | b]`. -/
def colDet (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ) (u : Fin (ν + 1) → ℤ) : ℤ :=
  (of fun r => (Fin.cons (u r) (b r) : Fin (ν + 1) → ℤ)).det

/-- The determinant of the matrix with the first row `v` and the further rows `c`. -/
def rowDet (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (v : Fin (ν + 1) → ℤ) : ℤ :=
  (of (Fin.cons v c : Fin (ν + 1) → Fin (ν + 1) → ℤ)).det

theorem colDet_eq (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ) (u : Fin (ν + 1) → ℤ) :
    colDet b u = ∑ p : Fin (ν + 1), (-1) ^ (p : ℕ) * u p * (b.submatrix p.succAbove id).det := by
  rw [colDet, det_succ_column_zero]; rfl

theorem rowDet_eq (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (v : Fin (ν + 1) → ℤ) :
    rowDet c v = ∑ q : Fin (ν + 1), (-1) ^ (q : ℕ) * v q * (c.submatrix id q.succAbove).det := by
  rw [rowDet, det_succ_row_zero]; rfl

theorem colDet_single (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ) (p : Fin (ν + 1)) :
    colDet b (Pi.single p 1) = (-1) ^ (p : ℕ) * (b.submatrix p.succAbove id).det := by
  rw [colDet_eq, Finset.sum_eq_single p] <;> simp +contextual

theorem rowDet_single (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (q : Fin (ν + 1)) :
    rowDet c (Pi.single q 1) = (-1) ^ (q : ℕ) * (c.submatrix id q.succAbove).det := by
  rw [rowDet_eq, Finset.sum_eq_single q] <;> simp +contextual

theorem rowDet_sum (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (v : Fin (ν + 1) → ℤ) :
    rowDet c v = ∑ q : Fin (ν + 1), v q * rowDet c (Pi.single q 1) := by
  rw [rowDet_eq]
  exact Finset.sum_congr rfl fun q _ => by rw [rowDet_single]; ring

theorem colDet_smul (d : ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ) (p : Fin (ν + 1)) :
    colDet (d • b) (Pi.single p 1) = d ^ ν * colDet b (Pi.single p 1) := by
  rw [colDet_single, colDet_single]
  have : (d • b).submatrix p.succAbove id = d • b.submatrix p.succAbove id := rfl
  rw [this, det_smul, Fintype.card_fin]; ring

theorem rowDet_smul (d : ℤ) (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (q : Fin (ν + 1)) :
    rowDet (d • c) (Pi.single q 1) = d ^ ν * rowDet c (Pi.single q 1) := by
  rw [rowDet_single, rowDet_single]
  have : (d • c).submatrix id q.succAbove = d • c.submatrix id q.succAbove := rfl
  rw [this, det_smul, Fintype.card_fin]; ring

/-- The bordered matrix. -/
def borderMat (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ)
    (W : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ) :
    Matrix (Fin ν ⊕ Fin (ν + 1)) (Fin ν ⊕ Fin (ν + 1)) ℤ := fromBlocks 0 (-c) b W

/-- The value for a matrix `W` of rank one. -/
theorem border_vecMulVec (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ)
    (u v : Fin (ν + 1) → ℤ) :
    (borderMat c b (vecMulVec u v)).det = colDet b u * rowDet c v := by
  let B : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ := of fun r => (Fin.cons (u r) (b r) : Fin (ν + 1) → ℤ)
  let Γ : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ := of (Fin.cons v c : Fin (ν + 1) → Fin (ν + 1) → ℤ)
  let J : Matrix (Fin ν) (Fin (ν + 1)) ℤ := of fun i k => if k = i.succ then 1 else 0
  let E : Matrix (Fin (ν + 1)) (Fin ν) ℤ := of fun k i => if k = i.succ then 1 else 0
  have hJE : J * E = 1 := by
    ext i k; simp [J, E, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hJΓ : J * Γ = c := by
    ext i k
    simp only [J, Γ, Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  have hBE : B * E = b := by
    ext i k; simp [B, E, Matrix.mul_apply]
  have hK : fromBlocks (0 : Matrix (Fin ν) (Fin ν) ℤ) (-J) E (1 - E * J) =
      fromBlocks 1 (-J) 0 1 * (fromBlocks 1 0 E 1 * fromBlocks 1 (-J) 0 1) := by
    simp only [fromBlocks_multiply]
    simp [hJE, sub_eq_add_neg, add_comm, Matrix.mul_add, ← Matrix.mul_assoc]
  have hKd : (fromBlocks (0 : Matrix (Fin ν) (Fin ν) ℤ) (-J) E (1 - E * J)).det = 1 := by
    rw [hK, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]; simp
  have hEJ : B * (1 - E * J) * Γ = vecMulVec u v := by
    have h1 : B * (1 - E * J) * Γ = B * Γ - b * c := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc, hBE, Matrix.mul_assoc b,
        hJΓ]
    rw [h1]
    ext i k
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, vecMulVec_apply]
    change u i * v k + ∑ x, b i x * c x k - ∑ x, b i x * c x k = _
    ring
  have h : borderMat c b (vecMulVec u v) = fromBlocks 1 0 0 B *
      (fromBlocks (0 : Matrix (Fin ν) (Fin ν) ℤ) (-J) E (1 - E * J) * fromBlocks 1 0 0 Γ) := by
    rw [borderMat, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    rw [hBE, ← Matrix.mul_assoc, hEJ, Matrix.neg_mul, hJΓ]
  rw [h, det_mul, det_mul, hKd, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]
  simp [colDet, rowDet, B, Γ]

/-- The rows of the bordered matrix, with the choice of the part `b` or the part `W` in each row. -/
def pick (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ)
    (W : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ) (S : Finset (Fin ν ⊕ Fin (ν + 1))) :
    Matrix (Fin ν ⊕ Fin (ν + 1)) (Fin ν ⊕ Fin (ν + 1)) ℤ :=
  of (S.piecewise (fromBlocks 0 (-c) b 0) (fromBlocks 0 0 0 W))

theorem border_expand (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ)
    (W : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ) :
    (borderMat c b W).det = ∑ S, (pick c b W S).det := by
  have h : borderMat c b W = (fromBlocks 0 (-c) b 0 : Matrix _ _ ℤ) +
      (fromBlocks 0 0 0 W : Matrix (Fin ν ⊕ Fin (ν + 1)) (Fin ν ⊕ Fin (ν + 1)) ℤ) := by
    rw [borderMat, fromBlocks_add]; simp
  rw [h]; exact det_add_expand _ _

theorem pick_eq_zero (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ)
    (W : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ) (S : Finset (Fin ν ⊕ Fin (ν + 1)))
    (hS : ∀ p, S ≠ univ.erase (Sum.inr p)) : (pick c b W S).det = 0 := by
  by_cases hl : ∀ i, Sum.inl i ∈ S
  · let D₁ : Fin ν ⊕ Fin (ν + 1) → ℤ := Sum.elim (fun _ => 2) fun _ => 1
    let D₂ : Fin ν ⊕ Fin (ν + 1) → ℤ := Sum.elim (fun _ => 1) fun r => if Sum.inr r ∈ S then 2 else 1
    have h1 : pick c b W S * diagonal D₁ = diagonal D₂ * pick c b W S := by
      ext a k
      rw [mul_diagonal, diagonal_mul]
      rcases a with a | a
      · rcases k with k | k <;> simp [pick, Finset.piecewise, hl, D₁, D₂]
      · by_cases ha : Sum.inr a ∈ S <;> rcases k with k | k <;>
          simp [pick, Finset.piecewise, ha, D₁, D₂, mul_comm]
    have h2 := congrArg det h1
    rw [det_mul, det_mul, det_diagonal, det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
      at h2
    simp only [D₁, D₂, Sum.elim_inl, Sum.elim_inr, prod_const,
      card_univ, Fintype.card_fin, Finset.prod_ite] at h2
    set k := (univ.filter fun r : Fin (ν + 1) => Sum.inr r ∈ S).card with hk
    have hkν : k ≠ ν := by
      intro hkν
      have h3 : (univ.filter fun r : Fin (ν + 1) => ¬ Sum.inr r ∈ S).card = 1 := by
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (ν + 1))))
          (p := fun r : Fin (ν + 1) => Sum.inr r ∈ S)
        rw [card_univ, Fintype.card_fin] at this; omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h3
      refine hS p ?_
      ext a
      rcases a with a | a
      · simp [hl]
      · have := Finset.ext_iff.1 hp a
        simp only [mem_filter, mem_univ, true_and, mem_singleton] at this
        simp only [mem_erase, mem_univ, and_true, ne_eq, Sum.inr.injEq]
        tauto
    by_contra h0
    have h4 : (2 : ℤ) ^ ν = 2 ^ k := by
      apply mul_left_cancel₀ h0; simp only [one_pow, mul_one, one_mul] at h2; rw [h2]; ring
    exact hkν (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h4.symm))
  · push Not at hl
    obtain ⟨i, hi⟩ := hl
    refine det_eq_zero_of_row_eq_zero (Sum.inl i) fun k => ?_
    rcases k with k | k <;> simp [pick, Finset.piecewise, hi]

theorem border_sum (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ)
    (W : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ) :
    (borderMat c b W).det = ∑ p, (pick c b W (univ.erase (Sum.inr p))).det := by
  rw [border_expand]
  have hinj : Function.Injective fun p : Fin (ν + 1) =>
      (univ : Finset (Fin ν ⊕ Fin (ν + 1))).erase (Sum.inr p) := by
    intro p q h
    have := Finset.ext_iff.1 h (Sum.inr p)
    simpa using this
  rw [← Finset.sum_image (s := univ) (g := fun p : Fin (ν + 1) =>
    (univ : Finset (Fin ν ⊕ Fin (ν + 1))).erase (Sum.inr p)) (f := fun S => (pick c b W S).det)
    (fun p _ q _ h => hinj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => pick_eq_zero c b W S fun p hp => hS ?_
  exact Finset.mem_image.2 ⟨p, mem_univ _, hp.symm⟩

/-- **The determinant of the bordered matrix.** -/
theorem det_border (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) (b : Matrix (Fin (ν + 1)) (Fin ν) ℤ)
    (W : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ) :
    (borderMat c b W).det =
      ∑ p, ∑ q, W p q * (colDet b (Pi.single p 1) * rowDet c (Pi.single q 1)) := by
  rw [border_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (pick c b W (univ.erase (Sum.inr p))).det =
      (borderMat c b (vecMulVec (Pi.single p 1) (W p))).det := by
    rw [border_sum, Finset.sum_eq_single p]
    · congr 1
      ext a k
      rcases a with a | a
      · simp [pick, Finset.piecewise]
      · by_cases ha : a = p
        · subst ha; rcases k with k | k <;> simp [pick, Finset.piecewise, vecMulVec_apply]
        · simp [pick, Finset.piecewise, ha]
    · intro p' _ hp
      refine det_eq_zero_of_row_eq_zero (Sum.inr p') fun k => ?_
      rcases k with k | k <;> simp [pick, Finset.piecewise, vecMulVec_apply, hp]
    · simp
  rw [h1, border_vecMulVec, rowDet_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

section green

variable {n : ℕ} {r : Type} [Fintype r] [DecidableEq r]

/-- `det C` times the matrix `G` of the paper, `eq:D`: `V · diag(C⁻¹, 0) · U`. -/
def greenMat (U V : Matrix (Fin n) (Fin n) ℤ) (e : Fin n ≃ r ⊕ Fin ν) (C : Matrix r r ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  V * (fromBlocks C.adjugate 0 0 0 : Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ).submatrix e e * U

/-- **The Green's function lemma of the paper (`lem:green`) to first order**, for a correction of rank `ν + 1`. -/
theorem det_green {A U V : Matrix (Fin n) (Fin n) ℤ} {e : Fin n ≃ r ⊕ Fin ν} {C : Matrix r r ℤ}
    (h : IsSplit A U V e C) (hC : C.det ≠ 0) (F : Matrix (Fin n) (Fin (ν + 1)) ℤ)
    (P : Matrix (Fin (ν + 1)) (Fin n) ℤ) (T S : Matrix (Fin (ν + 1)) (Fin (ν + 1)) ℤ)
    (hTS : T * S = 1) (hS : S.det = 1) :
    U.det * V.det * (A + F * (T * P)).det =
      ∑ p, ∑ q, (C.det • S + P * greenMat U V e C * F) p q *
        (colDet (of fun p i => P p ⬝ᵥ rightVec V e i) (Pi.single p 1) *
          rowDet (of fun i q => leftVec U e i ⬝ᵥ fun a => F a q) (Pi.single q 1)) := by
  set b : Matrix (Fin (ν + 1)) (Fin ν) ℤ := of fun p i => P p ⬝ᵥ rightVec V e i
  set c : Matrix (Fin ν) (Fin (ν + 1)) ℤ := of fun i q => leftVec U e i ⬝ᵥ fun a => F a q
  let a : Matrix r (Fin (ν + 1)) ℤ := (U * F).submatrix (fun i => e.symm (Sum.inl i)) id
  let β : Matrix (Fin (ν + 1)) r ℤ := (P * V).submatrix id (fun i => e.symm (Sum.inl i))
  have hST : S * T = 1 := mul_eq_one_comm.1 hTS
  let aa : Matrix (r ⊕ Fin ν) (Fin (ν + 1)) ℤ := (U * F).submatrix e.symm id
  let bb : Matrix (Fin (ν + 1)) (r ⊕ Fin ν) ℤ := (P * V).submatrix id e.symm
  -- the matrix in block form
  have h1 : U.det * V.det * (A + F * (T * P)).det =
      (fromBlocks (fromBlocks C 0 0 0 : Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ) (-aa) bb S).det := by
    have e1 : U.det * V.det * (A + F * (T * P)).det = (U * (A + F * (T * P)) * V).det := by
      rw [det_mul, det_mul]; ring
    have e2 : (U * (A + F * (T * P)) * V).submatrix e.symm e.symm =
        fromBlocks C 0 0 0 - (-aa) * (T * bb) := by
      rw [← h]
      have : U * (A + F * (T * P)) * V = U * A * V + U * F * (T * (P * V)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [this, Matrix.neg_mul, sub_neg_eq_add]; rfl
    have e3 : fromBlocks (fromBlocks C 0 0 0 : Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ) (-aa) bb S =
        fromBlocks 1 0 0 S * fromBlocks (fromBlocks C 0 0 0) (-aa) (T * bb) 1 := by
      rw [fromBlocks_multiply]
      simp [← Matrix.mul_assoc, hST]
    rw [e1, ← det_submatrix_equiv_self e.symm, e2, e3, det_mul, det_fromBlocks_zero₂₁, hS,
      det_fromBlocks_one₂₂]
    simp
  let E₁ : Matrix r (Fin ν ⊕ Fin (ν + 1)) ℤ := of fun i => Sum.elim (fun _ => 0) fun q => -a i q
  let E₂ : Matrix (Fin ν ⊕ Fin (ν + 1)) r ℤ := of (Sum.elim (fun _ _ => 0) fun p i => β p i)
  have h2 : (fromBlocks (fromBlocks C 0 0 0 : Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ) (-aa) bb S).det =
      (fromBlocks C E₁ E₂ (borderMat c b S)).det := by
    rw [← det_submatrix_equiv_self (Equiv.sumAssoc r (Fin ν) (Fin (ν + 1))).symm]
    congr 1
    ext i k
    rcases i with i | i | i <;> rcases k with k | k | k <;> rfl
  have h3 : fromBlocks 1 0 (-(E₂ * C.adjugate)) (C.det • 1) * fromBlocks C E₁ E₂ (borderMat c b S) =
      fromBlocks C E₁ 0 (borderMat (C.det • c) (C.det • b)
        (C.det • S + P * greenMat U V e C * F)) := by
    have g1 : P * greenMat U V e C * F = β * C.adjugate * a := by
      have : P * greenMat U V e C * F = (P * V) * ((fromBlocks C.adjugate 0 0 0 :
          Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ).submatrix e e * (U * F)) := by
        rw [greenMat]; simp only [Matrix.mul_assoc]
      rw [this]
      ext p q
      rw [Matrix.mul_assoc β, Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type]
      have z1 : ∀ i : Fin ν, ((fromBlocks C.adjugate 0 0 0 :
          Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ).submatrix e e * (U * F)) (e.symm (Sum.inr i)) q = 0 := by
        intro i
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [submatrix_apply, Equiv.apply_symm_apply]
        rcases e k with k' | k' <;> simp
      have z2 : ∀ i : r, ((fromBlocks C.adjugate 0 0 0 :
          Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ).submatrix e e * (U * F)) (e.symm (Sum.inl i)) q =
          (C.adjugate * a) i q := by
        intro i
        rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type, Matrix.mul_apply]
        simp only [submatrix_apply, Equiv.apply_symm_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rfl
      simp only [z1, z2, mul_zero, Finset.sum_const_zero, add_zero]
      rfl
    rw [fromBlocks_multiply]
    have b1 : -(E₂ * C.adjugate) * C + (C.det • (1 : Matrix (Fin ν ⊕ Fin (ν + 1)) (Fin ν ⊕ Fin (ν + 1)) ℤ)) * E₂ = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
        show (C.det • (1 : Matrix (Fin ν ⊕ Fin (ν + 1)) (Fin ν ⊕ Fin (ν + 1)) ℤ)) * E₂ = C.det • E₂ from
          (Matrix.smul_mul _ _ _).trans (by rw [Matrix.one_mul])]; simp
    have b2 : -(E₂ * C.adjugate) * E₁ + (C.det • 1) * borderMat c b S =
        borderMat (C.det • c) (C.det • b) (C.det • S + P * greenMat U V e C * F) := by
      rw [g1, Matrix.smul_mul, Matrix.one_mul]
      ext i k
      rw [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply]
      rcases i with i | i <;> rcases k with k | k
      · simp [E₁, borderMat]
      · have : ∀ x, (E₂ * C.adjugate) (Sum.inl i) x = 0 := fun x => by
          rw [Matrix.mul_apply]; simp [E₂]
        simp [this, borderMat]
      · simp [E₁, borderMat]
      · have h5 : ∀ x, (E₂ * C.adjugate) (Sum.inr i) x = (β * C.adjugate) i x := fun x => by
          rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
        simp only [h5, borderMat, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, E₁, of_apply,
          Sum.elim_inr, mul_neg, Finset.sum_neg_distrib, neg_neg, Matrix.mul_apply (M := β * C.adjugate)]
        ring
    rw [b1, b2]; simp
  have h4 := congrArg det h3
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul, det_one, mul_one,
    det_border] at h4
  simp only [colDet_smul, rowDet_smul] at h4
  have hcard : Fintype.card (Fin ν ⊕ Fin (ν + 1)) = ν + ν + 1 := by simp; ring
  rw [hcard, ← h2, ← h1] at h4
  refine mul_left_cancel₀ (pow_ne_zero (ν + ν + 1) hC) (h4.trans ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [pow_succ', pow_add]; ring

end green

end JonesFitting
