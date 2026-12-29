import JonesFitting.Border
import JonesFitting.Contract
import JonesFitting.Even

/-!
# The two parts of the first coefficient for odd nullity

For `ν = 2 k + 1` the coefficient of `x ^ (k + 1)` gets contributions from the choices of `k + 1`
crossings (a correction of rank `ν + 1`, evaluated with `det_green`) and from the choices of `k`
crossings (a first derivative at `x = 0`).
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries

namespace JonesFitting

variable {n ν : ℕ}

/-! ### Pairs as elements of a commutative ring -/

/-- The centre of the exterior algebra, a commutative ring that contains all pairs. -/
def PairRing (N : ℕ) : Type := Subalgebra.center ℤ (PairAlg N)

noncomputable instance (N : ℕ) : CommRing (PairRing N) :=
  inferInstanceAs (CommRing (Subalgebra.center ℤ (PairAlg N)))

/-- The inclusion of the centre in the exterior algebra. -/
noncomputable def PairRing.val {N : ℕ} : PairRing N →+* PairAlg N :=
  (Subalgebra.center ℤ (PairAlg N)).val.toRingHom

theorem PairRing.val_injective {N : ℕ} : Function.Injective (PairRing.val (N := N)) :=
  fun _ _ h => Subtype.ext h

/-- The pair `f ψ` as an element of the centre. -/
noncomputable def cPair (p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)) : PairRing (n + 1) :=
  (⟨pairElt p, Subalgebra.mem_center_iff.2 fun b => ((commute_pairElt p b).eq).symm⟩ :
    Subalgebra.center ℤ (PairAlg (n + 1)))

@[simp] theorem val_cPair (p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)) :
    PairRing.val (cPair p) = pairElt p := rfl

theorem val_prod_cPair (L : List (Pair (n + 1))) :
    PairRing.val (L.map cPair).prod = pairsElt L := by
  rw [map_list_prod, List.map_map]; rfl

theorem cPair_same (f ψ ψ' : Fin (n + 1) → ℤ) : cPair (f, ψ) * cPair (f, ψ') = 0 := by
  apply PairRing.val_injective
  rw [map_mul, map_zero, val_cPair, val_cPair]
  have h := (commute_pairElt (f, ψ) (ExteriorAlgebra.ι ℤ (f, 0))).eq
  calc pairElt (f, ψ) * pairElt (f, ψ') = (pairElt (f, ψ) * ExteriorAlgebra.ι ℤ (f, 0)) *
        ExteriorAlgebra.ι ℤ (0, ψ') := by rw [mul_assoc]; rfl
    _ = 0 := by rw [h, pairElt, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul]

/-- `Top` on the centre. -/
noncomputable def cTop (κ y : Fin ν → Fin (n + 1) → ℤ) : PairRing (n + 1) →ₗ[ℤ] ℤ :=
  Top κ y ∘ₗ (PairRing.val (N := n + 1)).toAddMonoidHom.toIntLinearMap

theorem cTop_prod (κ y : Fin ν → Fin (n + 1) → ℤ) (L : List (Pair (n + 1))) :
    cTop κ y (L.map cPair).prod = Top κ y (pairsElt L) := by
  rw [← val_prod_cPair]; rfl

/-! ### The top coefficient of a product with one form and one vector removed -/

theorem rowDet_congr {c c' : Matrix (Fin ν) (Fin (ν + 1)) ℤ} (q : Fin (ν + 1))
    (h : ∀ i r, r ≠ q → c i r = c' i r) : rowDet c (Pi.single q 1) = rowDet c' (Pi.single q 1) := by
  rw [rowDet_single, rowDet_single]
  congr 2
  ext i r
  exact h i _ (Fin.succAbove_ne q r)

theorem rowDet_move (c : Matrix (Fin ν) (Fin (ν + 1)) ℤ) {p q : Fin (ν + 1)} (hpq : p ≠ q) :
    rowDet (of fun i r => c i (if r = q then p else r)) (Pi.single p 1) =
      -rowDet c (Pi.single q 1) := by
  set c' : Matrix (Fin ν) (Fin (ν + 1)) ℤ := of fun i r => c i (if r = q then p else r)
  have h1 : rowDet (c'.submatrix id (Equiv.swap p q)) (Pi.single q 1) =
      -rowDet c' (Pi.single p 1) := by
    have h2 : (of (Fin.cons (Pi.single q 1) (c'.submatrix id (Equiv.swap p q)) :
        Fin (ν + 1) → Fin (ν + 1) → ℤ) : Matrix _ _ ℤ) =
        (of (Fin.cons (Pi.single p 1) c' : Fin (ν + 1) → Fin (ν + 1) → ℤ)).submatrix id
          (Equiv.swap p q) := by
      ext i r
      refine Fin.cases ?_ (fun i => ?_) i
      · change (Pi.single q 1 : Fin (ν + 1) → ℤ) r = (Pi.single p 1 : Fin (ν + 1) → ℤ) (Equiv.swap p q r)
        simp only [Pi.single_apply]
        congr 1
        rw [eq_iff_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      · rfl
    rw [rowDet, h2, det_permute', Equiv.Perm.sign_swap hpq, rowDet]; simp
  rw [← neg_eq_iff_eq_neg, ← h1]
  refine rowDet_congr q fun i r hr => ?_
  simp only [c', submatrix_apply, of_apply, id]
  by_cases hrp : r = p
  · subst hrp; simp
  · rw [Equiv.swap_apply_of_ne_of_ne hrp hr]; simp [hr]

theorem top_MP (κ y : Fin ν → Fin (n + 1) → ℤ) (L : List (Pair (n + 1))) (hL : L.length = ν + 1)
    (p q : Fin L.length) :
    cTop κ y (MP cPair L p q) = (if p = q then 1 else -1) *
      (colDet (of fun a i => (L.get (Fin.cast hL.symm a)).2 ⬝ᵥ y i) (Pi.single (Fin.cast hL p) 1) *
        rowDet (of fun i a => κ i ⬝ᵥ (L.get (Fin.cast hL.symm a)).1) (Pi.single (Fin.cast hL q) 1)) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = Fin.cast hL.symm p' := ⟨Fin.cast hL p, by simp⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = Fin.cast hL.symm q' := ⟨Fin.cast hL q, by simp⟩
  set f : Fin (ν + 1) → Pair (n + 1) := fun a => L.get (Fin.cast hL.symm a) with hf
  let g : Fin ν → Pair (n + 1) := fun i =>
    ((if p.succAbove i = q then f p else f (p.succAbove i)).1, (f (p.succAbove i)).2)
  have h1 : MP cPair L (Fin.cast hL.symm p) (Fin.cast hL.symm q) = ((List.ofFn g).map cPair).prod := by
    rw [List.map_ofFn, List.prod_ofFn, MP, ← (finCongr hL.symm).prod_comp,
      Fin.prod_univ_succAbove _ p]
    simp only [finCongr_apply, ite_true, one_mul, Fin.cast_inj, Fin.succAbove_ne, ite_false]
    rfl
  rw [h1, cTop_prod, top_pairsElt κ y _ (List.length_ofFn)]
  have h2 : (of fun i j : Fin ν => ((List.ofFn g).get (j.cast (List.length_ofFn).symm)).1 ⬝ᵥ κ i).det =
      (-1) ^ (p : ℕ) * rowDet (of fun i r => κ i ⬝ᵥ (f (if r = q then p else r)).1)
        (Pi.single p 1) := by
    rw [rowDet_single, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    congr 1
    ext i j
    simp only [of_apply, submatrix_apply, List.get_ofFn, g, id]
    rw [dotProduct_comm]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    split_ifs <;> rfl
  have h3 : (of fun i j : Fin ν => ((List.ofFn g).get (i.cast (List.length_ofFn).symm)).2 ⬝ᵥ y j).det =
      (-1) ^ (p : ℕ) * colDet (of fun a i => (f a).2 ⬝ᵥ y i) (Pi.single p 1) := by
    rw [colDet_single, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    congr 1
    ext i j
    simp only [of_apply, submatrix_apply, List.get_ofFn, g, id]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
  have h4 : (of fun i j : Fin ν => κ i ⬝ᵥ ((List.ofFn g).get (j.cast (List.length_ofFn).symm)).1).det =
      (of fun i j : Fin ν => ((List.ofFn g).get (j.cast (List.length_ofFn).symm)).1 ⬝ᵥ κ i).det := by
    congr 1; ext i j; simp only [of_apply]; exact dotProduct_comm _ _
  have hs : ((-1 : ℤ) ^ (p : ℕ)) * (-1) ^ (p : ℕ) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  rw [h4, h2, h3]
  simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.cast_inj]
  have h5 : rowDet (of fun i r => κ i ⬝ᵥ (f (if r = q then p else r)).1) (Pi.single p 1) =
      (if p = q then 1 else -1) * rowDet (of fun i a => κ i ⬝ᵥ (f a).1) (Pi.single q 1) := by
    split_ifs with hpq
    · subst hpq
      rw [one_mul]
      refine rowDet_congr p fun i r hr => ?_
      simp [hr]
    · rw [neg_one_mul]
      exact rowDet_move (of fun i a => κ i ⬝ᵥ (f a).1) hpq
  rw [h5]
  linear_combination (colDet (of fun a i => (f a).2 ⬝ᵥ y i) (Pi.single p 1) *
    ((if p = q then 1 else -1) * rowDet (of fun i a => κ i ⬝ᵥ (f a).1) (Pi.single q 1))) * hs

/-! ### The choices of `k + 1` crossings -/

/-- `det C · g(f, ψ)` with the function `g` of the paper, `eq:g`: `ψ B inc Ĝ pr f`. -/
def gHat (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (f ψ : Fin (n + 1) → ℤ) : ℤ :=
  (fun a : Fin n => (ψ ᵥ* burauInt w) a.succ) ⬝ᵥ (G *ᵥ fun a : Fin n => f a.succ)

/-- The weight of a contraction that uses `g`. -/
noncomputable def w₀ (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ)
    (p r : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)) : PairRing (n + 1) := (gHat w G r.1 p.2 : ℤ)

/-- The weight `det C · Γ` of a contraction of an earlier with a later pair. -/
noncomputable def w₁ (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (p r : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)) : PairRing (n + 1) :=
  ((d * (p.2 ⬝ᵥ r.1) + gHat w G r.1 p.2 : ℤ) : PairRing (n + 1))

theorem cTop_int_mul (κ y : Fin ν → Fin (n + 1) → ℤ) (a : ℤ) (z : PairRing (n + 1)) :
    cTop κ y ((a : PairRing (n + 1)) * z) = a * cTop κ y z := by
  rw [← zsmul_eq_mul, map_zsmul, smul_eq_mul]

section split

variable {r : Type} [Fintype r] [DecidableEq r] {U V : Matrix (Fin n) (Fin n) ℤ}
  {e : Fin n ≃ r ⊕ Fin ν} {C : Matrix r r ℤ}

omit [Fintype r] [DecidableEq r] in
theorem rowMat_rightVec (w : BraidWord (n + 1)) (h : IsSplit (redMat w) U V e C)
    (hU : IsUnit U.det) (L : List (Pair (n + 1))) (k : Fin L.length) (j : Fin ν) :
    rowMat w L k ⬝ᵥ rightVec V e j = (L.get k).2 ⬝ᵥ ext0 (rightVec V e) j := by
  have h3 := (redMat_mulVec_eq_zero w _).1 (mulVec_rightVec h hU j)
  have h4 : rowMat w L k ⬝ᵥ rightVec V e j =
      ((L.get k).2 ᵥ* burauInt w) ⬝ᵥ (Fin.cons 0 (rightVec V e j) : Fin (n + 1) → ℤ) := by
    simp only [dotProduct, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, mul_zero,
      zero_add]
    rfl
  rw [h4, ← dotProduct_mulVec, h3]; rfl

/-- The determinant of a choice with `ν + 1` pairs. -/
theorem choiceDet_succ (w : BraidWord (n + 1)) (h : IsSplit (redMat w) U V e C) (hU : IsUnit U.det)
    (hC : C.det ≠ 0) (L : List (Pair (n + 1))) (hL : L.length = ν + 1) :
    U.det * V.det * choiceDet w L = cTop (ext0 (leftVec U e)) (ext0 (rightVec V e))
      (RP cPair (w₀ w (greenMat U V e C)) (w₁ w (greenMat U V e C) C.det)
        ((C.det : ℤ) : PairRing (n + 1)) L) := by
  obtain ⟨T, hT, hc⟩ := one_sub_choice w L
  let c := finCongr hL.symm
  have h1 : colMat L * (T * rowMat w L) = (colMat L).submatrix id c *
      (T.submatrix c c * (rowMat w L).submatrix c id) := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  have h2 : T.submatrix c c * (upMat L).submatrix c c = 1 := by
    rw [submatrix_mul_equiv, hT, submatrix_one_equiv]
  have h3 : ((upMat L).submatrix c c).det = 1 := by rw [det_submatrix_equiv_self, det_upMat]
  rw [choiceDet, hc, h1, det_green h hC _ _ _ _ h2 h3, RP_eq, map_sum, ← c.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, ← c.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : (of fun a i => (rowMat w L).submatrix c id a ⬝ᵥ rightVec V e i) =
      of fun a i => (L.get (Fin.cast hL.symm a)).2 ⬝ᵥ ext0 (rightVec V e) i := by
    ext a i; exact rowMat_rightVec w h hU L _ i
  have e2 : (of fun i q => leftVec U e i ⬝ᵥ fun a => (colMat L).submatrix id c a q) =
      of fun i a => ext0 (leftVec U e) i ⬝ᵥ (L.get (Fin.cast hL.symm a)).1 := by
    ext i a; simp [ext0, dotProduct, Fin.sum_univ_succ, colMat, fMat, c]
  rw [e1, e2]
  have e3 : ((rowMat w L).submatrix c id * greenMat U V e C * (colMat L).submatrix id c) p q =
      gHat w (greenMat U V e C) (L.get (c q)).1 (L.get (c p)).2 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have e4 : ∃ a : ℤ, wt (w₀ w (greenMat U V e C)) (w₁ w (greenMat U V e C) C.det)
      ((C.det : ℤ) : PairRing (n + 1)) L (c p) (c q) = (a : PairRing (n + 1)) ∧
      a * (if c p = c q then 1 else -1) =
        (C.det • (upMat L).submatrix c c + (rowMat w L).submatrix c id * greenMat U V e C *
          (colMat L).submatrix id c) p q := by
    rw [Matrix.add_apply, e3, Matrix.smul_apply, submatrix_apply]
    simp only [upMat, of_apply, wt, w₀, w₁]
    split_ifs with g1 g2
    · refine ⟨_, by rw [g1, ← Int.cast_add], ?_⟩; simp [g1]
    · exact ⟨_, (Int.cast_neg _).symm, by simp⟩
    · exact ⟨_, (Int.cast_neg _).symm, by simp⟩
  obtain ⟨a, ha, ha'⟩ := e4
  rw [ha, cTop_int_mul, top_MP _ _ L hL, ← ha']
  simp only [c, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  ring

end split

/-! ### The first derivative of a determinant -/

/-- The determinant is an affine function of a multiple of a matrix of rank one. -/
theorem det_add_smul_vecMulVec {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (u v : Fin m → R) (c : R) :
    (A + c • vecMulVec u v).det = A.det + c * ((A + vecMulVec u v).det - A.det) := by
  have key : ∀ c : R, (A + c • vecMulVec u v).det =
      (Fin.cons (1 : R) (fun i => -v i) : Fin (m + 1) → R) 0 * A.det +
        c * ((A + vecMulVec u v).det - A.det) := by
    intro c
    let M : (Fin 1 ⊕ Fin m → R) → Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R := fun x =>
      (fromBlocks 1 (of fun _ j => -v j) 0 A).updateCol (Sum.inl 0) x
    have h1 : ∀ c : R, (M (Sum.elim (fun _ => 1) (c • u))).det = (A + c • vecMulVec u v).det := by
      intro c
      have : M (Sum.elim (fun _ => 1) (c • u)) =
          fromBlocks 1 (of fun _ j => -v j) (of fun i _ => c * u i) A := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [M, Fin.eq_zero]
      rw [this, det_fromBlocks_one₁₁]
      congr 1
      ext i j
      simp [Matrix.mul_apply, vecMulVec_apply, mul_assoc]
    have h2 : (Sum.elim (fun _ => 1) (c • u) : Fin 1 ⊕ Fin m → R) =
        (1 - c) • (Sum.elim (fun _ => 1) ((0 : R) • u) : Fin 1 ⊕ Fin m → R) +
          c • Sum.elim (fun _ => 1) ((1 : R) • u) := by
      ext i; rcases i with i | i <;> simp
    have h3 : (M (Sum.elim (fun _ => 1) (c • u))).det =
        (1 - c) * (M (Sum.elim (fun _ => 1) ((0 : R) • u))).det +
          c * (M (Sum.elim (fun _ => 1) ((1 : R) • u))).det := by
      conv_lhs => rw [h2]
      simp only [M]
      rw [det_updateCol_add, det_updateCol_smul, det_updateCol_smul]
    rw [h1, h1, h1, zero_smul, add_zero, one_smul] at h3
    rw [h3]; simp only [Fin.cons_zero]; ring
  rw [key c]; simp

/-- Two power series matrices that agree modulo `x ^ 2` have determinants with the same coefficient of
`x`. -/
theorem coeff_one_det_congr {m : ℕ} {A A' Y : Matrix (Fin m) (Fin m) ℤ⟦X⟧}
    (h : A = A' + (X : ℤ⟦X⟧) ^ 2 • Y) : coeff 1 A.det = coeff 1 A'.det := by
  have h1 : Ideal.Quotient.mk (Ideal.span {(X : ℤ⟦X⟧) ^ 2}) A.det =
      Ideal.Quotient.mk (Ideal.span {(X : ℤ⟦X⟧) ^ 2}) A'.det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h2 := Ideal.mem_span_singleton.1 ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 h1)
  have h3 := PowerSeries.X_pow_dvd_iff.1 h2 1 (by norm_num)
  rwa [map_sub, sub_eq_zero] at h3

theorem const_toS {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (Y : Matrix (Fin m) (Fin m) ℤ⟦X⟧) :
    (constantCoeff (R := ℤ)).mapMatrix (toS A + (X : ℤ⟦X⟧) • Y) = A := by
  ext1 a b
  simp only [RingHom.mapMatrix_apply, map_apply, toR, Matrix.add_apply, Matrix.smul_apply, map_add,
    smul_eq_mul, map_mul, constantCoeff_X, zero_mul, add_zero, eq_intCast, map_intCast]
  simp

/-- The coefficient of `x` in `det (A + x Σ u v)`. -/
theorem coeff_one_det {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (J : List ((Fin m → ℤ) × (Fin m → ℤ))) :
    coeff 1 (toS A + (X : ℤ⟦X⟧) • toS (J.map fun p => vecMulVec p.1 p.2).sum).det =
      (J.map fun p => (A + vecMulVec p.1 p.2).det - A.det).sum := by
  induction J with
  | nil =>
    have h : toS A + (X : ℤ⟦X⟧) • toS (0 : Matrix (Fin m) (Fin m) ℤ) =
        (Int.castRingHom ℤ⟦X⟧).mapMatrix A := by ext1 a b; simp [toR]
    simp only [List.map_nil, List.sum_nil]
    rw [h, ← RingHom.map_det]
    change coeff 1 ((A.det : ℤ) : ℤ⟦X⟧) = 0
    rw [← map_intCast (PowerSeries.C (R := ℤ)), coeff_C]; simp
  | cons p J ih =>
    set S := (J.map fun p => vecMulVec p.1 p.2).sum with hS
    have h1 : toS A + (X : ℤ⟦X⟧) • toS ((p :: J).map fun p => vecMulVec p.1 p.2).sum =
        (toS A + (X : ℤ⟦X⟧) • toS S) + (X : ℤ⟦X⟧) •
          vecMulVec (fun a => ((p.1 a : ℤ) : ℤ⟦X⟧)) (fun a => ((p.2 a : ℤ) : ℤ⟦X⟧)) := by
      rw [List.map_cons, List.sum_cons, ← hS]
      ext1 a b
      simp only [toR, Matrix.add_apply, Matrix.smul_apply, map_apply, vecMulVec_apply, smul_eq_mul,
        map_add, map_mul, eq_intCast]
      ring
    have h2 : toS A + (X : ℤ⟦X⟧) • toS S +
          vecMulVec (fun a => ((p.1 a : ℤ) : ℤ⟦X⟧)) (fun a => ((p.2 a : ℤ) : ℤ⟦X⟧)) =
        toS (A + vecMulVec p.1 p.2) + (X : ℤ⟦X⟧) • toS S := by
      ext1 a b
      simp only [toR, Matrix.add_apply, Matrix.smul_apply, map_apply, vecMulVec_apply, smul_eq_mul,
        map_add, map_mul, eq_intCast]
      ring
    rw [h1, det_add_smul_vecMulVec, map_add, ih, h2, show (1 : ℕ) = 0 + 1 from rfl, mul_comm X,
      coeff_succ_mul_X, coeff_zero_eq_constantCoeff_apply, map_sub, RingHom.map_det, RingHom.map_det,
      const_toS, const_toS, List.map_cons, List.sum_cons]
    ring

end JonesFitting
