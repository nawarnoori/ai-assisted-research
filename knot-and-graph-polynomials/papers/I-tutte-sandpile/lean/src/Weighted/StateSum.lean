import Weighted.Coefficients

/-!
# The weighted state sum of a closed braid word

A word is given by its positions `i m` and its weights `g m`, for `m < k`. Its trace is a sum over
the sets of levels at which the turn-back is chosen. With Lemma 8.4 this puts the coefficients of
the state sum in the Fitting ideals of the cokernel of the matrix `M`.
-/

open Matrix Finset JonesFitting PowerSeries TauCeti

namespace Weighted

/-- Multiplying out a product of factors `1 + G m` that do not commute. -/
theorem prod_one_add {M : Type*} [Ring M] : ∀ (k : ℕ) (G : Fin k → M),
    (List.ofFn fun m => 1 + G m).prod =
      ∑ b : Fin k → Bool, (List.ofFn fun m => if b m then G m else 1).prod := by
  intro k
  induction k with
  | zero => intro G; simp
  | succ k ih =>
    intro G
    rw [List.ofFn_succ, List.prod_cons, ih, ← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_mul, one_mul, Finset.mul_sum, add_comm]
    simp [Fin.consEquiv, List.ofFn_succ]

theorem prod_ite_smul {A M : Type*} [CommRing A] [Ring M] [Algebra A M] : ∀ (k : ℕ) (g : Fin k → A)
    (H : Fin k → M) (b : Fin k → Bool), (List.ofFn fun m => if b m then g m • H m else 1).prod =
      (∏ m, if b m then g m else 1) • (List.ofFn fun m => if b m then H m else 1).prod := by
  intro k
  induction k with
  | zero => intro g H b; simp
  | succ k ih =>
    intro g H b
    rw [List.ofFn_succ, List.prod_cons, ih (fun m => g m.succ), List.ofFn_succ, List.prod_cons,
      Fin.prod_univ_succ]
    split_ifs
    · rw [smul_mul_smul_comm]
    · rw [one_mul, one_mul, one_mul]

variable {k n : ℕ}

/-- The word with position `i m` and weight `g m` at level `m`. -/
def word {A : Type*} (i : Fin k → Fin n) (g : Fin k → A) : List (Fin n × A) :=
  List.ofFn fun m => (i m, g m)

section
variable {A : Type*} [CommRing A]

/-- The trace of a word is the sum of the traces of its pictures. -/
theorem tr_word (t : A) (i : Fin k → Fin n) (g : Fin k → A) :
    tr t (wordOp t (word i g)) =
      ∑ b : Fin k → Bool, (∏ m, if b m then g m else 1) * tr t (turnOp t i b) := by
  have h : wordOp t (word i g) =
      (List.ofFn fun m => 1 + g m • hop t (i m).castSucc (i m).succ).prod := by
    rw [wordOp, word, List.map_ofFn]; rfl
  rw [h, prod_one_add, tr_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [prod_ite_smul, tr_smul]; rfl

/-- The weighted state sum of a closed braid word on `n + 1` strands. For every choice `b` of the
levels with a turn-back there is one term: the product of the weights at these levels, times
`t ^ ((n + 1 + c - ℓ) / 2)`, times `x ^ (ℓ - 1)`, where `c` is the number of turn-backs, `ℓ` is the
number of closed curves and `x = 1 + t`. -/
noncomputable def stateSum (t : Aˣ) (i : Fin k → Fin n) (g : Fin k → A) : A :=
  ∑ b : Fin k → Bool, (∏ m, if b m then g m else 1) *
    (((t ^ (((n + 1 : ℕ) + turns b - curves i b : ℤ) / 2) : Aˣ) : A) *
      (1 + (t : A)) ^ (curves i b - 1))

theorem stateSum_eq_tr (t : Aˣ) (i : Fin k → Fin n) (g : Fin k → A) :
    stateSum t i g = tr (t : A) (wordOp (t : A) (word i g)) := by
  rw [tr_word, stateSum]
  exact Finset.sum_congr rfl fun b _ => by rw [lemma_trace]
end

variable {R : Type*} [CommRing R]

/-- The Fitting ideals of the cokernel of a square matrix are its ideals of minors. -/
theorem fittingIdeal_coker (M : Matrix (Fin n) (Fin n) R) (q : ℕ) :
    fittingIdeal R ((Fin n → R) ⧸ LinearMap.range M.mulVecLin) q = minorIdeal M (n - q) := by
  nontriviality R
  rw [fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _), Submodule.ker_mkQ,
    Module.finrank_fin_fun, Matrix.minorsIdeal_range_eq_span_det_submatrix, minorIdeal]
  congr 1
  ext d
  constructor
  · rintro ⟨rc, rfl⟩; exact ⟨rc.1, rc.2, rfl⟩
  · rintro ⟨f, g, rfl⟩; exact ⟨(f, g), rfl⟩

variable (R) in
/-- `t = x - 1`, a unit of `R⟦x⟧`. -/
noncomputable def tS : R⟦X⟧ˣ :=
  IsUnit.unit (a := (X - 1 : R⟦X⟧)) (by rw [isUnit_iff_constantCoeff]; simp)

theorem tS_val : ((tS R : R⟦X⟧ˣ) : R⟦X⟧) = X - 1 := rfl

/-- **The theorem for weighted closed braid words.** Let `g m` be any power series over any
commutative ring `R`. The coefficient of `x ^ j` in the weighted state sum lies in the Fitting ideal
`Fitt_{2j}` of the cokernel of `M`. -/
theorem coeff_stateSum_mem_fittingIdeal (i : Fin k → Fin n) (g : Fin k → R⟦X⟧) (j : ℕ) :
    coeff j (stateSum (tS R) i g) ∈
      fittingIdeal R ((Fin n → R) ⧸ LinearMap.range (wordM (word i g)).mulVecLin) (2 * j) := by
  rw [fittingIdeal_coker, stateSum_eq_tr, tS_val]
  exact coeff_tr_mem _ j

end Weighted
