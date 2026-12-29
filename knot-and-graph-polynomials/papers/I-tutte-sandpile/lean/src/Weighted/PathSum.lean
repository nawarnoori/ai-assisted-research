import Mathlib

/-!
# The trace of a product of matrices as a sum over closed paths

Also: the number of functions that are constant along the pairs of a relation is a power of the
number of values, with the number of classes of the relation as the exponent.
-/

open Matrix Finset

namespace Weighted

variable {A S : Type*} [CommRing A] [Fintype S] [DecidableEq S]

theorem prod_ofFn_apply : ∀ (k : ℕ) (M : Fin k → Matrix S S A) (a b : S),
    (List.ofFn M).prod a b = ∑ σ : Fin (k + 1) → S, if σ 0 = a ∧ σ (Fin.last k) = b then
      ∏ m, M m (σ m.castSucc) (σ m.succ) else 0 := by
  intro k
  induction k with
  | zero =>
    intro M a b
    rw [List.ofFn_zero, List.prod_nil, ← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [Matrix.one_apply, ite_and]
  | succ k ih =>
    intro M a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (k + 2) => S).sum_comp, Fintype.sum_prod_type]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset S))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ,
      Fin.prod_univ_succ (n := k), Fin.castSucc_zero, ← Fin.succ_castSucc, ite_and, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The trace of a product is a sum over closed paths of states. -/
theorem trace_prod_ofFn (k : ℕ) (M : Fin k → Matrix S S A) :
    trace (List.ofFn M).prod = ∑ σ : Fin (k + 1) → S, if σ 0 = σ (Fin.last k) then
      ∏ m, M m (σ m.castSucc) (σ m.succ) else 0 := by
  simp only [trace, Matrix.diag_apply, prod_ofFn_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ 0 = σ (Fin.last k)
  · rw [Finset.sum_eq_single (σ 0)]
    · simp [h]
    · intro b _ hb; simp [hb.symm]
    · simp
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (h1.trans h2.symm) h

omit [Fintype S] [DecidableEq S] in
/-- The functions that respect a relation, counted. -/
theorem card_respecting {V : Type*} [Finite V] (r : V → V → Prop) (T : Type*) [Finite T] :
    Nat.card {f : V → T // ∀ x y, r x y → f x = f y} = Nat.card T ^ Nat.card (Quot r) := by
  have e : {f : V → T // ∀ x y, r x y → f x = f y} ≃ (Quot r → T) :=
    { toFun := fun f => Quot.lift f.1 f.2
      invFun := fun g => ⟨fun x => g (Quot.mk r x), fun x y h => congrArg g (Quot.sound h)⟩
      left_inv := fun f => rfl
      right_inv := fun g => by funext q; induction q using Quot.ind; rfl }
  rw [Nat.card_congr e, Nat.card_fun]

/-- A product over a list in which some factors are left out. -/
def pick {k n : ℕ} (i : Fin k → Fin n) (b : Fin k → Bool) : List (Fin n) :=
  (List.ofFn fun m => if b m then [i m] else []).flatten

theorem prod_map_pick {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) :
    ∀ (k : ℕ) (i : Fin k → Fin n) (b : Fin k → Bool),
      ((pick i b).map f).prod = (List.ofFn fun m => if b m then f (i m) else 1).prod := by
  intro k
  induction k with
  | zero => intro i b; simp [pick]
  | succ k ih =>
    intro i b
    have := ih (fun m => i m.succ) (fun m => b m.succ)
    simp only [pick] at this ⊢
    rw [List.ofFn_succ, List.flatten_cons, List.map_append, List.prod_append, this, List.ofFn_succ,
      List.prod_cons]
    congr 1
    split_ifs <;> simp

end Weighted
