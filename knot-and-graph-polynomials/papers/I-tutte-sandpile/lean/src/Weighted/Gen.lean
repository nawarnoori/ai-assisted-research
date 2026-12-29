import Mathlib
import TauCeti.Logic.Function.Update
import TauCeti.LinearAlgebra.Matrix.ExtendLast

/-!
# Operators built from a cup and a cap on two places

A state is a function `Fin n → Bool`. `gen cu ca j k` acts on the places `j` and `k` by the matrix
`cu ⊗ ca` of rank one and leaves the other places alone. The relations of the Temperley-Lieb algebra
follow from identities for the two functions `cu` and `ca`. The computations follow the file
`TauCeti/Algebra/TemperleyLieb/MarkovTrace.lean`, which treats one special case.
-/

open Matrix Finset Function

namespace Weighted

variable {A : Type*} [CommRing A] {n : ℕ} (cu ca : Bool → Bool → A)

/-- The operator that acts as `cu ⊗ ca` on the places `j`, `k` and as the identity elsewhere. -/
def gen (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) A :=
  Matrix.of fun s u => if ∀ l ∉ ({j, k} : Finset (Fin n)), s l = u l then
    cu (s j) (s k) * ca (u j) (u k) else 0

theorem gen_apply (j k : Fin n) (s u : Fin n → Bool) :
    gen cu ca j k s u = if ∀ l ∉ ({j, k} : Finset (Fin n)), s l = u l then
      cu (s j) (s k) * ca (u j) (u k) else 0 := rfl

theorem gen_mul_apply {j k : Fin n} (hjk : j ≠ k) (X : Matrix (Fin n → Bool) (Fin n → Bool) A)
    (s u : Fin n → Bool) :
    (gen cu ca j k * X) s u =
      cu (s j) (s k) * ∑ b, ∑ c, ca b c * X (update (update s j b) k c) u := by
  classical
  rw [Matrix.mul_apply]
  simp only [gen_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have himage : Finset.univ.filter (fun t : Fin n → Bool ↦ ∀ l ∉ ({j, k} : Finset (Fin n)),
      s l = t l) = Finset.univ.image fun bc : Bool × Bool ↦ update (update s j bc.1) k bc.2 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    constructor
    · intro h
      refine ⟨t j, t k, funext fun l ↦ ?_⟩
      by_cases hlk : l = k
      · subst hlk; simp
      by_cases hlj : l = j
      · subst hlj; simp [hjk]
      rw [update_of_ne hlk, update_of_ne hlj]
      exact h l (by simp [hlj, hlk])
    · rintro ⟨b, c, rfl⟩ l hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rw [update_of_ne hl.2, update_of_ne hl.1]
  rw [himage, Finset.sum_image]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [hjk]
    ring
  · rintro ⟨b, c⟩ - ⟨b', c'⟩ - h
    have hj := congrFun h j
    have hk := congrFun h k
    simp [hjk] at hj hk
    simp [hj, hk]

/-- Closing a loop multiplies the operator by the loop value. -/
theorem gen_mul_self (d : A) (hd : ∑ b, ∑ c, ca b c * cu b c = d) {j k : Fin n} (hjk : j ≠ k) :
    gen cu ca j k * gen cu ca j k = d • gen cu ca j k := by
  ext s u
  rw [gen_mul_apply cu ca hjk, Matrix.smul_apply, gen_apply]
  simp only [gen_apply,
    forall_notMem_update_eq_iff_of_mem (show k ∈ ({j, k} : Finset (Fin n)) by simp),
    forall_notMem_update_eq_iff_of_mem (show j ∈ ({j, k} : Finset (Fin n)) by simp)]
  simp only [update_self, update_of_ne hjk]
  split_ifs
  · simp only [← mul_assoc, ← Finset.sum_mul, hd, smul_eq_mul]; ring
  · simp

theorem gen_zigzag_left (d : A)
    (hz : ∀ (x y : Bool) (z : A), ∑ b, ∑ c, ca b c * (cu c x * ∑ b', ∑ c', ca b' c' *
      (if c' = y then cu b b' * z else 0)) = if x = y then d * z else 0)
    {j k l : Fin n} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) :
    gen cu ca j k * gen cu ca k l * gen cu ca j k = d • gen cu ca j k := by
  ext s u
  rw [mul_assoc, gen_mul_apply cu ca hjk]
  simp_rw [gen_mul_apply cu ca hkl]
  have hl : l ∉ ({j, k} : Finset (Fin n)) := by simp [hjl.symm, hkl.symm]
  simp only [Matrix.smul_apply, gen_apply, forall_notMem_update_eq_iff_of_notMem hl,
    forall_notMem_update_eq_iff_of_mem (show k ∈ insert l ({j, k} : Finset (Fin n)) by simp),
    forall_notMem_update_eq_iff_of_mem (show j ∈ insert l ({j, k} : Finset (Fin n)) by simp),
    Finset.forall_notMem_iff_forall_notMem_insert (p := fun l ↦ s l = u l) hl]
  simp only [update_self, update_of_ne hjk, update_of_ne hkl.symm, update_of_ne hjl.symm,
    update_of_ne hkl, update_of_ne hjl]
  by_cases hA : ∀ m ∉ insert l ({j, k} : Finset (Fin n)), s m = u m
  · simp only [eq_true hA, true_and]
    rw [hz]
    split_ifs
    · rw [smul_eq_mul]; ring
    · simp
  · simp only [eq_false hA, false_and, ite_false, mul_zero, Finset.sum_const_zero, smul_zero]

theorem gen_zigzag_right (d : A)
    (hz : ∀ (x y : Bool) (z : A), ∑ b, ∑ c, ca b c * (cu x b * ∑ b', ∑ c', ca b' c' *
      (if b' = y then cu c' c * z else 0)) = if x = y then d * z else 0)
    {j k l : Fin n} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) :
    gen cu ca k l * gen cu ca j k * gen cu ca k l = d • gen cu ca k l := by
  ext s u
  rw [mul_assoc, gen_mul_apply cu ca hkl]
  simp_rw [gen_mul_apply cu ca hjk]
  have hj : j ∉ ({k, l} : Finset (Fin n)) := by simp [hjk, hjl]
  simp only [Matrix.smul_apply, gen_apply,
    forall_notMem_update_eq_iff_of_mem (show k ∈ ({k, l} : Finset (Fin n)) by simp),
    forall_notMem_update_eq_iff_of_mem (show k ∈ insert j ({k, l} : Finset (Fin n)) by simp),
    forall_notMem_update_eq_iff_of_notMem hj,
    forall_notMem_update_eq_iff_of_mem (show l ∈ insert j ({k, l} : Finset (Fin n)) by simp),
    Finset.forall_notMem_iff_forall_notMem_insert (p := fun l ↦ s l = u l) hj]
  simp only [update_self, update_of_ne hjk, update_of_ne hkl.symm, update_of_ne hjl.symm,
    update_of_ne hkl, update_of_ne hjl]
  by_cases hA : ∀ m ∉ insert j ({k, l} : Finset (Fin n)), s m = u m
  · simp only [eq_true hA, true_and]
    rw [hz]
    split_ifs
    · rw [smul_eq_mul]; ring
    · simp
  · simp only [eq_false hA, false_and, ite_false, mul_zero, Finset.sum_const_zero, smul_zero]

theorem gen_mul_gen_comm {j k l m : Fin n} (hjk : j ≠ k) (hlm : l ≠ m) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) :
    gen cu ca j k * gen cu ca l m = gen cu ca l m * gen cu ca j k := by
  ext s u
  rw [gen_mul_apply cu ca hjk, gen_mul_apply cu ca hlm]
  have hk : k ∉ ({l, m} : Finset (Fin n)) := by simp [hkl, hkm]
  have hj : j ∉ insert k ({l, m} : Finset (Fin n)) := by simp [hjk, hjl, hjm]
  have hm : m ∉ ({j, k} : Finset (Fin n)) := by simp [hjm.symm, hkm.symm]
  have hl : l ∉ insert m ({j, k} : Finset (Fin n)) := by simp [hlm, hjl.symm, hkl.symm]
  have hS : insert j (insert k ({l, m} : Finset (Fin n))) = insert l (insert m {j, k}) := by
    ext; simp; tauto
  simp only [gen_apply, forall_notMem_update_eq_iff_of_notMem hk,
    forall_notMem_update_eq_iff_of_notMem hj, forall_notMem_update_eq_iff_of_notMem hm,
    forall_notMem_update_eq_iff_of_notMem hl, hS]
  simp only [update_of_ne hjl.symm, update_of_ne hjm.symm, update_of_ne hkl.symm,
    update_of_ne hkm.symm, update_of_ne hjl, update_of_ne hjm, update_of_ne hkl,
    update_of_ne hkm]
  by_cases hA : ∀ x ∉ insert l (insert m ({j, k} : Finset (Fin n))), s x = u x
  · simp only [eq_true hA, true_and, ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
    ring
  · simp only [eq_false hA, false_and, ite_false, mul_zero, Finset.sum_const_zero]

/-- An operator that does not touch the last place is extended from fewer places. -/
theorem gen_castSucc {m : ℕ} (j k : Fin m) :
    gen cu ca j.castSucc k.castSucc =
      extendLast (α := fun _ : Fin (m + 1) => Bool) (gen cu ca j k) := by
  ext s t
  rw [extendLast_apply, gen_apply, gen_apply]
  have hiff : (∀ l ∉ ({j.castSucc, k.castSucc} : Finset (Fin (m + 1))), s l = t l) ↔
      s (Fin.last m) = t (Fin.last m) ∧ ∀ l ∉ ({j, k} : Finset (Fin m)),
        Fin.init s l = Fin.init t l := by
    rw [Fin.forall_fin_succ', and_comm]
    simp [Fin.init, (Fin.castSucc_lt_last j).ne', (Fin.castSucc_lt_last k).ne']
  simp only [hiff, ite_and]
  congr

/-- The trace of an operator with one more, untouched, place. -/
theorem trace_extendLast_bool {m : ℕ} (X : Matrix (Fin m → Bool) (Fin m → Bool) A) :
    trace (extendLast (α := fun _ : Fin (m + 1) => Bool) X) = 2 * trace X := by
  rw [trace, ← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, extendLast_apply, Fin.snocEquiv, Equiv.coe_fn_mk, ite_true,
    Fin.init_snoc]
  rw [Fintype.sum_bool, two_mul]; rfl

/-- Capping the last place with the place before it. -/
theorem trace_extendLast_mul_gen {m : ℕ} (hc : ∀ y y', ∑ c, cu y c * ca y' c = if y = y' then 1 else 0)
    (X : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) A) :
    trace (extendLast (α := fun _ : Fin (m + 2) => Bool) X *
      gen cu ca (Fin.last m).castSucc (Fin.last (m + 1))) = trace X := by
  classical
  have key : ∀ u s : Fin (m + 1) → Bool, ∑ c, gen cu ca (Fin.last m).castSucc (Fin.last (m + 1))
      (Fin.snoc u c : Fin (m + 2) → Bool) (Fin.snoc s c : Fin (m + 2) → Bool) =
      if u = s then 1 else 0 := by
    intro u s
    have hiff : ∀ c : Bool, (∀ l ∉ ({(Fin.last m).castSucc, Fin.last (m + 1)} : Finset (Fin (m + 2))),
        (Fin.snoc u c : Fin (m + 2) → Bool) l = (Fin.snoc s c : Fin (m + 2) → Bool) l) ↔
        ∀ l, l ≠ Fin.last m → u l = s l := by
      intro c
      rw [Fin.forall_fin_succ']
      simp only [Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton, Fin.val_castSucc, Fin.val_last,
        Fin.snoc_castSucc, Fin.snoc_last, not_or, ne_eq, implies_true, and_true]
      exact ⟨fun h l hl => h l ⟨hl, by omega⟩, fun h l hl => h l hl.1⟩
    simp only [gen_apply, hiff, Fin.snoc_castSucc, Fin.snoc_last]
    by_cases h : ∀ l, l ≠ Fin.last m → u l = s l
    · simp only [eq_true h, ite_true]
      rw [hc]
      congr 1
      refine propext ⟨fun h' => funext fun l => ?_, fun h' => by rw [h']⟩
      by_cases hl : l = Fin.last m
      · rw [hl, h']
      · exact h l hl
    · have : u ≠ s := fun h' => h fun l _ => by rw [h']
      simp [eq_false h, this]
  rw [trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [← (Fin.snocEquiv fun _ : Fin (m + 2) ↦ Bool).sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ (c : Bool) (s : Fin (m + 1) → Bool),
      ∑ u, extendLast (α := fun _ : Fin (m + 2) => Bool) X
          ((Fin.snocEquiv fun _ : Fin (m + 2) ↦ Bool) (c, s)) u *
        gen cu ca (Fin.last m).castSucc (Fin.last (m + 1)) u
          ((Fin.snocEquiv fun _ : Fin (m + 2) ↦ Bool) (c, s)) =
      ∑ u : Fin (m + 1) → Bool, X s u * gen cu ca (Fin.last m).castSucc (Fin.last (m + 1))
        (Fin.snoc u c : Fin (m + 2) → Bool) (Fin.snoc s c : Fin (m + 2) → Bool) := by
    intro c s
    rw [← (Fin.snocEquiv fun _ : Fin (m + 2) ↦ Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp [extendLast_apply, Fin.snocEquiv]
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [extendLast_apply, Fin.snocEquiv, hc'.symm]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, key]
  simp

end Weighted
