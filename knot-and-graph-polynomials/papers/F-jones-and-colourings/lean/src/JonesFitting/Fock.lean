import Mathlib
import TauCeti.KnotTheory.TemperleyLieb

/-!
# Exterior powers of a matrix as matrices on spin states

A spin state `s : Fin n → Bool` of TauCeti's model stands for the product of the basis vectors
`e l` with `s l = false` in the exterior algebra of `Fin n → R`. For a matrix `c`, `lam c` is the
matrix of the induced map of the exterior algebra in this basis. A crossing acts as a combination of
two such matrices (`one_add_smul_spinGenerator`), and the weighted trace of `lam c` is a
determinant (`trace_lam`).
-/

open Matrix Finset

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The set of occupied places of a spin state: those with spin `false`. -/
def occ : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun s := univ.filter fun l => s l = false
  invFun K l := decide (l ∉ K)
  left_inv s := by ext l; cases h : s l <;> simp [h]
  right_inv K := by ext l; simp

theorem mem_occ (s : Fin n → Bool) (l : Fin n) : l ∈ occ s ↔ s l = false := by simp [occ]

variable (R n) in
/-- The basis of the exterior algebra of `Fin n → R` indexed by spin states. -/
noncomputable def stateBasis : Module.Basis (Fin n → Bool) R (ExteriorAlgebra R (Fin n → R)) :=
  (Pi.basisFun R (Fin n)).ExteriorAlgebra.reindex occ.symm

/-- The matrix, on spin states, of the map that `c` induces on the exterior algebra. -/
noncomputable def lam (c : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n → Bool) (Fin n → Bool) R :=
  LinearMap.toMatrix (stateBasis R n) (stateBasis R n)
    (ExteriorAlgebra.map (Matrix.toLin' c)).toLinearMap

theorem lam_mul (c d : Matrix (Fin n) (Fin n) R) : lam (c * d) = lam c * lam d := by
  rw [lam, lam, lam, ← LinearMap.toMatrix_comp]
  congr 1
  rw [Matrix.toLin'_mul, ← ExteriorAlgebra.map_comp_map]
  rfl

theorem lam_one : lam (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [lam, Matrix.toLin'_one, ExteriorAlgebra.map_id]
  exact LinearMap.toMatrix_id _

/-! ### The weighted trace -/

theorem repr_coe (m : ℕ) (z : ⋀[R]^m (Fin n → R)) (K : Set.powersetCard (Fin n) m) :
    (Pi.basisFun R (Fin n)).ExteriorAlgebra.repr (z : ExteriorAlgebra R (Fin n → R)) K =
      ((Pi.basisFun R (Fin n)).exteriorPower m).repr z K := by
  set b := Pi.basisFun R (Fin n)
  have : (Finsupp.lapply (K : Finset (Fin n))) ∘ₗ b.ExteriorAlgebra.repr.toLinearMap ∘ₗ
      (⋀[R]^m (Fin n → R)).subtype =
      (Finsupp.lapply K) ∘ₗ (b.exteriorPower m).repr.toLinearMap := by
    refine (b.exteriorPower m).ext fun J => ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, Module.Basis.repr_self]
    rw [← ExteriorAlgebra.basis_eq_coe_basis, Module.Basis.repr_self]
    simp [Finsupp.single_apply, Subtype.ext_iff]
  exact LinearMap.congr_fun this z

theorem lam_diag (c : Matrix (Fin n) (Fin n) R) (s : Fin n → Bool) :
    lam c s s = (c.submatrix (↑) (↑) : Matrix (occ s) (occ s) R).det := by
  set b := Pi.basisFun R (Fin n)
  set K := occ s with hK
  let K' : Set.powersetCard (Fin n) K.card := Set.powersetCard.ofCard (s := K) rfl
  have h1 : stateBasis R n s = (b.exteriorPower _ K' : ExteriorAlgebra R (Fin n → R)) := by
    rw [← ExteriorAlgebra.basis_eq_coe_basis]
    simp [stateBasis, K', b, hK]
  have h2 : ExteriorAlgebra.map (Matrix.toLin' c) (stateBasis R n s) =
      ((exteriorPower.map K.card (Matrix.toLin' c) (b.exteriorPower _ K') :
        ⋀[R]^(K.card) (Fin n → R)) : ExteriorAlgebra R (Fin n → R)) := by
    rw [h1, exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
  rw [lam, LinearMap.toMatrix_apply]
  change (stateBasis R n).repr (ExteriorAlgebra.map (Matrix.toLin' c) (stateBasis R n s)) s = _
  rw [h2]
  have h3 : ∀ z, (stateBasis R n).repr z s = b.ExteriorAlgebra.repr z (K' : Finset (Fin n)) := by
    intro z; simp [stateBasis, K', b, hK]
  rw [h3, repr_coe, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti]
  let e : Fin K.card ≃ K := (K.orderIsoOfFin rfl).toEquiv
  rw [← det_submatrix_equiv_self e, ← det_transpose]
  congr 1
  ext i j
  simp [b, e, K', Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The weighted trace of `lam c` is a determinant. -/
theorem trace_lam (y : Fin n → R) (c : Matrix (Fin n) (Fin n) R) :
    trace (diagonal (fun s => ∏ l ∈ occ s, y l) * lam c) = (1 + diagonal y * c).det := by
  rw [add_comm]
  have := (detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_add_univ
    (diagonal y * c) (1 : Matrix (Fin n) (Fin n) R)
  refine Eq.trans ?_ this.symm
  rw [trace, ← occ.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := Matrix.det_piecewise_one_eq_submatrix_det (diagonal y * c) (occ s)
  refine Eq.trans ?_ h.symm
  rw [Matrix.diag_apply, diagonal_mul, lam_diag]
  have : ((diagonal y * c).submatrix (↑) (↑) : Matrix (occ s) (occ s) R) =
      Matrix.of fun (i j : occ s) => y i * (c.submatrix (↑) (↑) : Matrix (occ s) (occ s) R) i j := by
    ext i j; simp [diagonal_mul]
  rw [this, det_mul_column, Finset.prod_coe_sort (occ s) y]

/-! ### A state as an ordered product, and the action of a crossing -/

/-- The factor of place `l` in the ordered product of a state. -/
noncomputable def factor (s : Fin n → Bool) (l : Fin n) : ExteriorAlgebra R (Fin n → R) :=
  if s l then 1 else ExteriorAlgebra.ι R (Pi.single l 1)

theorem list_prod_filter {M α : Type*} [Monoid M] (p : α → Bool) (f : α → M) (L : List α) :
    ((L.filter p).map f).prod = (L.map fun a => if p a then f a else 1).prod := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h, ih]

theorem stateBasis_eq_prod (s : Fin n → Bool) :
    stateBasis R n s = ((List.finRange n).map (factor s)).prod := by
  have hsort : (occ s).sort = (List.finRange n).filter fun l => !s l := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm)
      (Finset.pairwise_sort _ _) ((List.pairwise_le_finRange n).filter _) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((List.nodup_finRange n).filter _)).2 fun l => ?_
    simp [mem_occ]
  have h1 : stateBasis R n s =
      (((occ s).sort).map fun l => ExteriorAlgebra.ι R (Pi.single l (1 : R))).prod := by
    simp only [stateBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [ExteriorAlgebra.basis_apply]
    change (List.ofFn fun i => ExteriorAlgebra.ι R (Pi.basisFun R (Fin n)
      (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm (occ s)).2 i))).prod = _
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map, Pi.basisFun_apply]
    rfl
  rw [h1, hsort, list_prod_filter]
  congr 2
  funext l
  cases h : s l <;> simp [factor, h]

theorem finRange_split {j k : Fin n} (h : (k : ℕ) = j + 1) :
    ∃ L₁ L₂ : List (Fin n), List.finRange n = L₁ ++ j :: k :: L₂ ∧
      (∀ l ∈ L₁, l ≠ j ∧ l ≠ k) ∧ ∀ l ∈ L₂, l ≠ j ∧ l ≠ k := by
  have hk : (k : ℕ) < n := k.isLt
  refine ⟨(List.finRange n).take j, (List.finRange n).drop (j + 2), ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (j : ℕ) (List.finRange n)]
    rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp; omega)]
    congr 2
    · simp
    · congr 1
      ext; simp [h]
  · constructor
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      simp at hi
      constructor <;> (intro he; have := congrArg Fin.val he; simp at this; omega)
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      constructor <;> (intro he; have := congrArg Fin.val he; simp at this; omega)

/-- The matrix that is the identity outside the places `j`, `k` and `!![p, p'; r, r']` on them. -/
def blk (j k : Fin n) (p p' r r' : R) : Matrix (Fin n) (Fin n) R := Matrix.of fun a b =>
  if b = j then (if a = j then p else if a = k then r else 0)
  else if b = k then (if a = j then p' else if a = k then r' else 0)
  else if a = b then 1 else 0

/-- The images of the three kinds of basis vectors under a block matrix. -/
theorem blk_single {j k : Fin n} (hjk : j ≠ k) (p p' r r' : R) :
    (blk j k p p' r r' *ᵥ Pi.single j 1 = p • Pi.single j 1 + r • Pi.single k 1) ∧
    (blk j k p p' r r' *ᵥ Pi.single k 1 = p' • Pi.single j 1 + r' • Pi.single k 1) ∧
    ∀ l, l ≠ j → l ≠ k → blk j k p p' r r' *ᵥ Pi.single l 1 = Pi.single l 1 := by
  refine ⟨?_, ?_, fun l hj hk => ?_⟩
  · ext a
    by_cases h1 : a = j
    · subst h1; simp [blk, hjk]
    · by_cases h2 : a = k <;> simp [blk, h1, h2, hjk.symm]
  · ext a
    by_cases h1 : a = j
    · subst h1; simp [blk, hjk, hjk.symm]
    · by_cases h2 : a = k
      · subst h2; simp [blk, hjk.symm]
      · simp [blk, h1, h2, hjk.symm]
  · ext a
    simp [blk, hj, hk, Pi.single_apply]

/-- The action of a block matrix on a state changes only the two factors at `j` and `k`. -/
theorem map_blk_state {j k : Fin n} (h : (k : ℕ) = j + 1) (t : Fin n → Bool) :
    ∃ P Q : ExteriorAlgebra R (Fin n → R),
      (∀ s : Fin n → Bool, (∀ l, l ≠ j → l ≠ k → s l = t l) →
        stateBasis R n s = P * (factor s j * factor s k) * Q) ∧
      ∀ p p' r r' : R, ExteriorAlgebra.map (Matrix.toLin' (blk j k p p' r r')) (stateBasis R n t) =
        P * (ExteriorAlgebra.map (Matrix.toLin' (blk j k p p' r r')) (factor t j) *
          ExteriorAlgebra.map (Matrix.toLin' (blk j k p p' r r')) (factor t k)) * Q := by
  have hjk : j ≠ k := by rintro rfl; omega
  obtain ⟨L₁, L₂, hL, h₁, h₂⟩ := finRange_split h
  refine ⟨(L₁.map (factor t)).prod, (L₂.map (factor t)).prod, fun s hs => ?_, fun p p' r r' => ?_⟩
  · have e₁ : L₁.map (factor (R := R) s) = L₁.map (factor t) :=
      List.map_congr_left fun l hl => by simp [factor, hs l (h₁ l hl).1 (h₁ l hl).2]
    have e₂ : L₂.map (factor (R := R) s) = L₂.map (factor t) :=
      List.map_congr_left fun l hl => by simp [factor, hs l (h₂ l hl).1 (h₂ l hl).2]
    rw [stateBasis_eq_prod, hL]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, e₁, e₂, mul_assoc]
  · have e : ∀ L : List (Fin n), (∀ l ∈ L, l ≠ j ∧ l ≠ k) →
        ExteriorAlgebra.map (Matrix.toLin' (blk j k p p' r r')) (L.map (factor t)).prod =
          (L.map (factor t)).prod := by
      intro L hL'
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun l hl => ?_
      have := (blk_single hjk p p' r r').2.2 l (hL' l hl).1 (hL' l hl).2
      cases ht : t l <;> simp [factor, ht, ExteriorAlgebra.map_apply_ι, this]
    rw [stateBasis_eq_prod, hL]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_mul,
      e L₁ h₁, e L₂ h₂, mul_assoc]

open TauCeti.TemperleyLieb Function

/-- The column of a generator matrix, as an element of the exterior algebra. -/
theorem sum_spinGenerator (q : Rˣ) {j k : Fin n} (hjk : j ≠ k) (t : Fin n → Bool)
    {E : Type*} [AddCommGroup E] [Module R E] (v : (Fin n → Bool) → E) :
    ∑ s, spinGenerator q j k s t • v s = spinCap q (t j) (t k) •
      (-(q : R) • v (update (update t j true) k false) + v (update (update t j false) k true)) := by
  classical
  set t₁ := update (update t j true) k false with ht₁
  set t₂ := update (update t j false) k true with ht₂
  have h12 : t₁ ≠ t₂ := fun h => by simpa [ht₁, ht₂] using congrFun h k
  have a₁ : ∀ l ∉ ({j, k} : Finset (Fin n)), t₁ l = t l := fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [ht₁, update_of_ne hl.2, update_of_ne hl.1]
  have a₂ : ∀ l ∉ ({j, k} : Finset (Fin n)), t₂ l = t l := fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [ht₂, update_of_ne hl.2, update_of_ne hl.1]
  rw [← Finset.sum_subset (Finset.subset_univ {t₁, t₂}), Finset.sum_pair h12]
  · rw [spinGenerator_apply, spinGenerator_apply, ite_eq_left a₁, ite_eq_left a₂]
    simp only [ht₁, ht₂, update_self, update_of_ne hjk, spinCup_true_false, spinCup_false_true]
    module
  · intro s _ hs
    rw [spinGenerator_apply]
    split_ifs with hA
    · have : spinCup q (s j) (s k) = 0 := by
        cases hj : s j <;> cases hk : s k <;> simp
        · exfalso; apply hs
          have : s = t₂ := by
            ext1 l
            by_cases h1 : l = k
            · subst h1; simp [ht₂, hk]
            by_cases h2 : l = j
            · subst h2; simp [ht₂, hj, update_of_ne hjk]
            rw [a₂ l (by simp [h1, h2]), hA l (by simp [h1, h2])]
          simp [this]
        · exfalso; apply hs
          have : s = t₁ := by
            ext1 l
            by_cases h1 : l = k
            · subst h1; simp [ht₁, hk]
            by_cases h2 : l = j
            · subst h2; simp [ht₁, hj, update_of_ne hjk]
            rw [a₁ l (by simp [h1, h2]), hA l (by simp [h1, h2])]
          simp [this]
      simp [this]
    · simp

/-- **A crossing is a combination of two exterior powers.** The matrix `1 + α e` on spin states is
`μ` times the exterior power of a matrix that differs from the identity only at the places `j, k`,
plus `1 - μ` times the exterior power of the identity with the places `j, k` set to zero. -/
theorem one_add_smul_spinGenerator (q : Rˣ) {j k : Fin n} (h : (k : ℕ) = j + 1)
    (α μ p p' r r' : R) (h₁ : μ * p = 1 - α * ((q⁻¹ : Rˣ) : R)) (h₂ : μ * r = α)
    (h₃ : μ * p' = α) (h₄ : μ * r' = 1 - α * q) (h₅ : μ * (p * r' - r * p') = 1) :
    1 + α • spinGenerator q j k = μ • lam (blk j k p p' r r') + (1 - μ) • lam (blk j k 0 0 0 0) := by
  have hjk : j ≠ k := by rintro rfl; omega
  set b := stateBasis R n
  -- compare the two sides column by column inside the exterior algebra
  refine (LinearMap.toMatrix b b).symm.injective (b.ext fun t => ?_)
  obtain ⟨P, Q, hP, hmap⟩ := map_blk_state (R := R) h t
  have hlam : ∀ c : Matrix (Fin n) (Fin n) R, (LinearMap.toMatrix b b).symm (lam c) (b t) =
      ExteriorAlgebra.map (Matrix.toLin' c) (b t) := fun c => by
    rw [lam, LinearEquiv.symm_apply_apply]; rfl
  have hgen : (LinearMap.toMatrix b b).symm (spinGenerator q j k) (b t) =
      ∑ s, spinGenerator q j k s t • b s := by
    rw [LinearMap.toMatrix_symm, Matrix.toLin_self]
  have hone : (LinearMap.toMatrix b b).symm (1 : Matrix (Fin n → Bool) (Fin n → Bool) R) (b t) = b t := by
    rw [LinearMap.toMatrix_symm, Matrix.toLin_one]; rfl
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hlam, hlam, hgen, hone, sum_spinGenerator q hjk, hmap, hmap, hP t fun _ _ _ => rfl,
    hP _ (fun l hj hk => by simp [update_of_ne hk, update_of_ne hj]),
    hP _ (fun l hj hk => by simp [update_of_ne hk, update_of_ne hj])]
  have b₁ := blk_single hjk p p' r r'
  have b₀ := blk_single hjk (0 : R) 0 0 0
  set X := ExteriorAlgebra.ι R (Pi.single j (1 : R) : Fin n → R)
  set Y := ExteriorAlgebra.ι R (Pi.single k (1 : R) : Fin n → R)
  have hXX : X * X = 0 := ExteriorAlgebra.ι_sq_zero _
  have hYY : Y * Y = 0 := ExteriorAlgebra.ι_sq_zero _
  have hYX : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have fac : ∀ s : Fin n → Bool, ∀ l, factor (R := R) s l =
      if s l then 1 else ExteriorAlgebra.ι R (Pi.single l 1) := fun _ _ => rfl
  cases htj : t j <;> cases htk : t k <;>
    simp only [fac, htj, htk, update_self, update_of_ne hjk, ite_true, Bool.false_eq_true, ite_false,
      ExteriorAlgebra.map_apply_ι, Matrix.toLin'_apply, b₁.1, b₁.2.1, b₀.1, b₀.2.1, map_add,
      map_smul, map_one, spinCap_self, spinCap_true_false, spinCap_false_true, zero_smul, add_zero,
      mul_one, one_mul, mul_zero, zero_mul, smul_zero, map_zero]
  · -- both places occupied
    have : (p • X + r • Y) * (p' • X + r' • Y) = (p * r' - r * p') • (X * Y) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, hXX, hYY, hYX]
      module
    rw [this, mul_smul_comm, smul_mul_assoc, smul_smul, h₅, one_smul]
  · -- only `j` occupied
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    rw [h₁, h₂]
    match_scalars
    · ring
    · linear_combination α * q.inv_mul
  · -- only `k` occupied
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    rw [h₃, h₄]
    match_scalars <;> ring
  · -- no place occupied
    rw [← add_smul]; simp

end JonesFitting
