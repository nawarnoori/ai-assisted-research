import JonesFitting.Fock
import Weighted.Gen

/-!
# The operators `h_i` with a free parameter `t`

Paper I, Section 8. `A` is any commutative ring, `t` any element of it, and `x = 1 + t`. A state
`s : Fin n → Bool` stands for the product of the basis vectors `ε_l` with `s l = false`, so `hop t j k`
is the matrix of the operator `h_i` for the neighbouring places `j = i`, `k = i + 1`.
-/

open Matrix Finset JonesFitting Function

namespace Weighted

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The value `1` if exactly one of two places is occupied. -/
def cup (a b : Bool) : A := if a = b then 0 else 1

/-- The coefficient in `h_i`: `t` for `ε_i`, `1` for `ε_{i+1}`, and `0` for `1` and
`ε_i ∧ ε_{i+1}`. -/
def cap (t : A) : Bool → Bool → A
  | false, true => t
  | true, false => 1
  | _, _ => 0

/-- The operator `h_i` of the paper as a matrix on states. -/
def hop (t : A) (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) A :=
  gen cup (cap t) j k

/-- The column of `h_i`: the image of a state is `cap` times the sum of the two states in which
exactly one of the places `j`, `k` is occupied. This is formula (19) of the paper. -/
theorem sum_hop (t : A) {j k : Fin n} (hjk : j ≠ k) (u : Fin n → Bool)
    {E : Type*} [AddCommGroup E] [Module A E] (v : (Fin n → Bool) → E) :
    ∑ s, hop t j k s u • v s = cap t (u j) (u k) •
      (v (update (update u j false) k true) + v (update (update u j true) k false)) := by
  classical
  set t₁ := update (update u j false) k true with ht₁
  set t₂ := update (update u j true) k false with ht₂
  have h12 : t₁ ≠ t₂ := fun h => by simpa [ht₁, ht₂] using congrFun h k
  have a₁ : ∀ l ∉ ({j, k} : Finset (Fin n)), t₁ l = u l := fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [ht₁, update_of_ne hl.2, update_of_ne hl.1]
  have a₂ : ∀ l ∉ ({j, k} : Finset (Fin n)), t₂ l = u l := fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [ht₂, update_of_ne hl.2, update_of_ne hl.1]
  rw [← Finset.sum_subset (Finset.subset_univ {t₁, t₂}), Finset.sum_pair h12]
  · simp only [hop, gen_apply]
    rw [ite_eq_left a₁, ite_eq_left a₂]
    simp only [ht₁, ht₂, update_self, update_of_ne hjk, cup]
    simp
  · intro s _ hs
    simp only [hop, gen_apply]
    split_ifs with hA
    · have : cup (A := A) (s j) (s k) = 0 := by
        rw [cup, ite_eq_left_iff]
        intro hne
        exfalso; apply hs
        have hoff : ∀ l, l ≠ j → l ≠ k → s l = u l := fun l h1 h2 => hA l (by simp [h1, h2])
        cases hj : s j <;> cases hk : s k
        · simp [hj, hk] at hne
        · have : s = t₁ := by
            ext1 l
            by_cases h1 : l = k
            · subst h1; simp [ht₁, hk]
            by_cases h2 : l = j
            · subst h2; simp [ht₁, hj, update_of_ne hjk]
            rw [a₁ l (by simp [h1, h2]), hoff l h2 h1]
          simp [this]
        · have : s = t₂ := by
            ext1 l
            by_cases h1 : l = k
            · subst h1; simp [ht₂, hk]
            by_cases h2 : l = j
            · subst h2; simp [ht₂, hj, update_of_ne hjk]
            rw [a₂ l (by simp [h1, h2]), hoff l h2 h1]
          simp [this]
        · simp [hj, hk] at hne
      simp [this]
    · simp

/-- **Lemma 8.1 of the paper**, first relation: `h_i ^ 2 = x h_i` with `x = 1 + t`. -/
theorem hop_mul_self (t : A) (j k : Fin n) (hjk : j ≠ k) :
    hop t j k * hop t j k = (1 + t) • hop t j k :=
  gen_mul_self _ _ _ (by simp [cup, cap]) hjk

/-- **Lemma 8.1 of the paper**, second relation: `h_i h_{i+1} h_i = t h_i`. -/
theorem hop_mul_hop_succ (t : A) {j k l : Fin n} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) :
    hop t j k * hop t k l * hop t j k = t • hop t j k :=
  gen_zigzag_left _ _ _ (fun x y z => by cases x <;> cases y <;> simp [cup, cap]) hjk hkl hjl

/-- **Lemma 8.1 of the paper**, second relation: `h_{i+1} h_i h_{i+1} = t h_{i+1}`. -/
theorem hop_mul_hop_pred (t : A) {j k l : Fin n} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) :
    hop t k l * hop t j k * hop t k l = t • hop t k l :=
  gen_zigzag_right _ _ _ (fun x y z => by cases x <;> cases y <;> simp [cup, cap]) hjk hkl hjl

/-- **Lemma 8.1 of the paper**, third relation: `h_i h_j = h_j h_i` for disjoint pairs of places. -/
theorem hop_mul_hop_comm (t : A) {j k l m : Fin n} (hjk : j ≠ k) (hlm : l ≠ m) (hjl : j ≠ l)
    (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) :
    hop t j k * hop t l m = hop t l m * hop t j k :=
  gen_mul_gen_comm _ _ hjk hlm hjl hjm hkl hkm

/-- The matrix of the map `b_{i,g}(f) = f + g θ_i(f) ω_i` of the paper. -/
def bMat (t g : A) (j k : Fin n) : Matrix (Fin n) (Fin n) A :=
  blk j k (1 + g * t) g (g * t) (1 + g)

/-- The projection `Π_i` onto the states in which both places are occupied. -/
def both (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) A :=
  diagonal fun s => if s j = false ∧ s k = false then 1 else 0

section
variable {j k : Fin n}

theorem toLin_lam (c : Matrix (Fin n) (Fin n) A) (u : Fin n → Bool) :
    (LinearMap.toMatrix (stateBasis A n) (stateBasis A n)).symm (lam c) (stateBasis A n u) =
      ExteriorAlgebra.map (Matrix.toLin' c) (stateBasis A n u) := by
  rw [lam, LinearEquiv.symm_apply_apply]; rfl

theorem toLin_hop (t : A) (hjk : j ≠ k) (u : Fin n → Bool) :
    (LinearMap.toMatrix (stateBasis A n) (stateBasis A n)).symm (hop t j k) (stateBasis A n u) =
      cap t (u j) (u k) • (stateBasis A n (update (update u j false) k true) +
        stateBasis A n (update (update u j true) k false)) := by
  rw [LinearMap.toMatrix_symm, Matrix.toLin_self, sum_hop t hjk]

theorem toLin_one (u : Fin n → Bool) :
    (LinearMap.toMatrix (stateBasis A n) (stateBasis A n)).symm 1 (stateBasis A n u) =
      stateBasis A n u := by
  rw [LinearMap.toMatrix_symm, Matrix.toLin_one]; rfl

/-- **Two exterior powers.** If `μ = 1 + g x` has the inverse `ν`, then `1 + g h_i` is `μ` times the
exterior power of `ν b_{i,g}` (on the two places), plus `1 - μ` times the exterior power of the
identity with the two places set to zero. This replaces Step 1 of Lemma 8.4 of the paper. -/
theorem one_add_smul_hop (t g ν : A) (h : (k : ℕ) = j + 1) (hν : (1 + g * (1 + t)) * ν = 1) :
    1 + g • hop t j k = (1 + g * (1 + t)) •
        lam (blk j k (ν * (1 + g * t)) (ν * g) (ν * (g * t)) (ν * (1 + g))) +
      (1 - (1 + g * (1 + t))) • lam (blk j k 0 0 0 0) := by
  have hjk : j ≠ k := by rintro rfl; omega
  refine (LinearMap.toMatrix (stateBasis A n) (stateBasis A n)).symm.injective
    ((stateBasis A n).ext fun u => ?_)
  obtain ⟨P, Q, hP, hmap⟩ := map_blk_state (R := A) h u
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [toLin_lam, toLin_lam, toLin_hop t hjk, toLin_one, hmap, hmap, hP u fun _ _ _ => rfl,
    hP _ (fun l hj hk => by simp [update_of_ne hk, update_of_ne hj]),
    hP _ (fun l hj hk => by simp [update_of_ne hk, update_of_ne hj])]
  have b₁ := blk_single hjk (ν * (1 + g * t)) (ν * g) (ν * (g * t)) (ν * (1 + g))
  have b₀ := blk_single hjk (0 : A) 0 0 0
  set X := ExteriorAlgebra.ι A (Pi.single j (1 : A) : Fin n → A)
  set Y := ExteriorAlgebra.ι A (Pi.single k (1 : A) : Fin n → A)
  have hXX : X * X = 0 := ExteriorAlgebra.ι_sq_zero _
  have hYY : Y * Y = 0 := ExteriorAlgebra.ι_sq_zero _
  have hYX : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have fac : ∀ s : Fin n → Bool, ∀ l, factor (R := A) s l =
      if s l then 1 else ExteriorAlgebra.ι A (Pi.single l 1) := fun _ _ => rfl
  cases htj : u j <;> cases htk : u k <;>
    simp only [fac, htj, htk, update_self, update_of_ne hjk, ite_true, Bool.false_eq_true, ite_false,
      ExteriorAlgebra.map_apply_ι, Matrix.toLin'_apply, b₁.1, b₁.2.1, b₀.1, b₀.2.1, map_add,
      map_smul, map_one, cap, zero_smul, add_zero, one_smul,
      mul_one, one_mul, mul_zero, zero_mul, smul_zero, map_zero]
  · have : ((ν * (1 + g * t)) • X + (ν * (g * t)) • Y) * ((ν * g) • X + (ν * (1 + g)) • Y) =
        (ν * ν * (1 + g * (1 + t))) • (X * Y) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, hXX, hYY, hYX]
      module
    rw [this, mul_smul_comm, smul_mul_assoc, smul_smul]
    have e : (1 + g * (1 + t)) * (ν * ν * (1 + g * (1 + t))) = 1 := by
      linear_combination ((1 + g * (1 + t)) * ν + 1) * hν
    rw [e, one_smul]
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    match_scalars
    · linear_combination -(1 + g * t) * hν
    · linear_combination -(g * t) * hν
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    match_scalars
    · linear_combination -(1 + g) * hν
    · linear_combination -g * hν
  · rw [← add_smul]; simp

/-- **Lemma 8.3 of the paper**: `1 + g h_i = Λ(b_{i,g}) (1 - x g' Π_i)` with `g' = g / (1 + g x)`. The
quotient is given by an element `g'` with `(1 + g x) g' = g`. -/
theorem lemma_factor (t g g' : A) (h : (k : ℕ) = j + 1) (hg : (1 + g * (1 + t)) * g' = g) :
    1 + g • hop t j k = lam (bMat t g j k) * (1 - ((1 + t) * g') • both j k) := by
  have hjk : j ≠ k := by rintro rfl; omega
  refine (LinearMap.toMatrix (stateBasis A n) (stateBasis A n)).symm.injective
    ((stateBasis A n).ext fun u => ?_)
  obtain ⟨P, Q, hP, hmap⟩ := map_blk_state (R := A) h u
  have hdiag : (LinearMap.toMatrix (stateBasis A n) (stateBasis A n)).symm
      (lam (bMat t g j k) * (1 - ((1 + t) * g') • both j k)) (stateBasis A n u) =
      (1 - ((1 + t) * g') * if u j = false ∧ u k = false then 1 else 0) •
        ExteriorAlgebra.map (Matrix.toLin' (bMat t g j k)) (stateBasis A n u) := by
    rw [← toLin_lam, LinearMap.toMatrix_symm, Matrix.toLin_self, Matrix.toLin_self, smul_sum]
    refine sum_congr rfl fun s _ => ?_
    have : (1 - ((1 + t) * g') • both j k : Matrix (Fin n → Bool) (Fin n → Bool) A) =
        diagonal fun s => 1 - ((1 + t) * g') * if s j = false ∧ s k = false then 1 else 0 := by
      rw [both, ← diagonal_one, ← diagonal_smul, diagonal_sub]; rfl
    rw [this, mul_diagonal, smul_smul, mul_comm]
  rw [hdiag, bMat]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [toLin_hop t hjk, toLin_one, hmap, hP u fun _ _ _ => rfl,
    hP _ (fun l hj hk => by simp [update_of_ne hk, update_of_ne hj]),
    hP _ (fun l hj hk => by simp [update_of_ne hk, update_of_ne hj])]
  have b₁ := blk_single hjk (1 + g * t) g (g * t) (1 + g)
  set X := ExteriorAlgebra.ι A (Pi.single j (1 : A) : Fin n → A)
  set Y := ExteriorAlgebra.ι A (Pi.single k (1 : A) : Fin n → A)
  have hXX : X * X = 0 := ExteriorAlgebra.ι_sq_zero _
  have hYY : Y * Y = 0 := ExteriorAlgebra.ι_sq_zero _
  have hYX : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have fac : ∀ s : Fin n → Bool, ∀ l, factor (R := A) s l =
      if s l then 1 else ExteriorAlgebra.ι A (Pi.single l 1) := fun _ _ => rfl
  cases htj : u j <;> cases htk : u k <;>
    simp only [fac, htj, htk, update_self, update_of_ne hjk, ite_true, Bool.false_eq_true, ite_false,
      ExteriorAlgebra.map_apply_ι, Matrix.toLin'_apply, b₁.1, b₁.2.1,
      map_add, map_smul, map_one, cap, zero_smul, add_zero, one_smul, and_self, and_true, and_false,
      reduceCtorEq, sub_zero,
      mul_one, one_mul, mul_zero, smul_zero]
  · have : ((1 + g * t) • X + (g * t) • Y) * (g • X + (1 + g) • Y) =
        (1 + g * (1 + t)) • (X * Y) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, hXX, hYY, hYX]
      module
    rw [this, mul_smul_comm, smul_mul_assoc, smul_smul]
    have e : (1 - (1 + t) * g') * (1 + g * (1 + t)) = 1 := by linear_combination -(1 + t) * hg
    rw [e, one_smul]
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    module
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
    module

end

end Weighted
