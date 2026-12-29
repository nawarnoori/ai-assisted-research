import Mathlib
import TauCeti.KnotTheory.TemperleyLieb

/-!
# Opening one strand of a closed braid

The weighted trace of TauCeti's spin model gives the unknot the value `δ`. If only the states with
an empty first place are summed, the result is smaller by the factor `δ` (up to a unit). This is
the closure in which the first strand is left open. Using it, no factor `1 + t` is lost.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb

namespace JonesFitting

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The projection to the states whose first place is empty (spin `true`). -/
def openProj (n : ℕ) : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R :=
  diagonal fun s => if s 0 then 1 else 0

theorem openProj_succ (n : ℕ) : openProj (R := R) (n + 1) = extendLast (openProj n) := by
  ext s t
  rw [extendLast_apply, openProj, openProj, diagonal_apply, diagonal_apply]
  have h : s = t ↔ s (Fin.last _) = t (Fin.last _) ∧ Fin.init s = Fin.init t := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self t, h1, h2]
  have h0 : Fin.init s 0 = s 0 := rfl
  by_cases h1 : s (Fin.last _) = t (Fin.last _)
  · by_cases h2 : Fin.init s = Fin.init t
    · simp [h.2 ⟨h1, h2⟩]
      rfl
    · have : s ≠ t := fun e => h2 (h.1 e).2
      rw [ite_eq_right this, ite_eq_left h1]
      exact (ite_eq_right h2).symm
  · have : s ≠ t := fun e => h1 (h.1 e).1
    simp [this, h1]

/-- The weighted trace over the states whose first place is empty. -/
def openTrace {n : ℕ} (X : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R) : R :=
  trace (diagonal (spinWeight q) * (openProj n * X))

theorem trace_rotate {m : Type*} [Fintype m] (D P C B : Matrix m m R) :
    trace (D * (P * (C * B))) = trace (B * D * (P * C)) := by
  rw [mul_assoc B, trace_mul_comm B]
  simp only [mul_assoc]

theorem openTrace_add {n : ℕ} (X Y : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R) :
    openTrace q (X + Y) = openTrace q X + openTrace q Y := by
  simp [openTrace, mul_add]

theorem openTrace_smul {n : ℕ} (r : R) (X : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R) :
    openTrace q (r • X) = r * openTrace q X := by
  simp [openTrace]

/-- `extendLast` for spin states, with its type written out. -/
def xl {m : ℕ} : Matrix (Fin m → Bool) (Fin m → Bool) R →ₐ[R]
    Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) R :=
  extendLast (α := fun _ : Fin (m + 1) => Bool)

/-- The Markov property of the open trace: capping the last strand between `A` and `B`. -/
theorem openTrace_cap {n : ℕ} (A B : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R)
    (h : diagonal (spinWeight q) * xl B = xl B * diagonal (spinWeight q))
    (h' : diagonal (spinWeight q) * B = B * diagonal (spinWeight q)) :
    openTrace q (xl A * spinGenerator q (Fin.last n).castSucc (Fin.last (n + 1)) * xl B) =
      openTrace q (A * B) := by
  have hP : openProj (R := R) (n + 1) = xl (openProj n) := openProj_succ n
  have hM : ∀ X : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R,
      trace (diagonal (spinWeight q) *
        (xl X * spinGenerator q (Fin.last n).castSucc (Fin.last (n + 1)))) =
        trace (diagonal (spinWeight q) * X) :=
    trace_diagonal_spinWeight_mul_extendLast_mul_spinGenerator q
  generalize spinGenerator q (Fin.last n).castSucc (Fin.last (n + 1)) = G at hM ⊢
  rw [openTrace, openTrace, hP, trace_rotate, ← h]
  have : diagonal (spinWeight q) * xl B * (xl (openProj n) * (xl A * G)) =
      diagonal (spinWeight q) * (xl (B * openProj n * A) * G) := by
    simp only [map_mul, mul_assoc]
  rw [this, hM, mul_assoc B, ← mul_assoc _ B, h', mul_assoc B, trace_mul_comm B]
  simp only [mul_assoc]

/-- **The full closure is `δ` times the closure with one strand left open**, up to the unit `-q`. -/
theorem neg_q_mul_markovTrace {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) :
    ∀ (n : ℕ) (y : TemperleyLieb R δ (n + 1)),
      -(q : R) * markovTrace q hδ y = δ * openTrace q (spinRep q hδ y) := by
  intro n
  induction n with
  | zero =>
    intro y
    have hy : y = algebraMap R _ (aug y) := by
      rw [← algEquivOfLeOne_apply δ le_rfl y, ← algEquivOfLeOne_symm_apply δ le_rfl,
        AlgEquiv.symm_apply_apply]
    rw [hy, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, markovTrace_one, map_one,
      openTrace_smul]
    have : openTrace q (1 : Matrix (Fin (0 + 1) → Bool) (Fin (0 + 1) → Bool) R) = -(q : R) := by
      rw [openTrace, mul_one, openProj, diagonal_mul_diagonal, trace_diagonal,
        ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
      simp [spinWeight_def]
    rw [this, smul_eq_mul]; ring
  | succ n ih =>
    intro y
    have hy : y ∈ (⊤ : Submodule R (TemperleyLieb R δ (n + 2))) := Submodule.mem_top
    rw [← span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top n] at hy
    induction hy using Submodule.span_induction with
    | mem s hs =>
      rcases hs with ⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
      · rw [markovTrace_strandIncl, spinRep_strandIncl, openTrace, openProj_succ, ← map_mul,
          trace_diagonal_spinWeight_mul_extendLast, sum_markovWeight, ← hδ]
        have := ih a
        rw [openTrace] at this
        rw [← this]; ring
      · -- move `b` around the trace, then use the Markov property for an arbitrary matrix
        have h1 : openTrace q (spinRep q hδ (strandIncl a * e δ (Fin.last n) * strandIncl b)) =
            openTrace q (spinRep q hδ (a * b)) := by
          have hE : spinRep q hδ (e δ (Fin.last n) : TemperleyLieb R δ (n + 2)) =
              spinGenerator q (Fin.last n).castSucc (Fin.last (n + 1)) := spinRep_e _ _ _
          have hs : ∀ x : TemperleyLieb R δ (n + 1), spinRep q hδ (strandIncl x) =
              xl (spinRep q hδ x) := spinRep_strandIncl q hδ
          have hcomm := (commute_diagonal_spinWeight_spinRep q hδ (strandIncl b)).eq
          rw [hs] at hcomm
          rw [map_mul, map_mul, map_mul, hE, hs, hs]
          exact openTrace_cap q _ _ hcomm (commute_diagonal_spinWeight_spinRep q hδ b).eq
        rw [h1, ← ih, markovTrace_mul_comm, ← mul_assoc, ← map_mul,
          markovTrace_strandIncl_mul_e_last, markovTrace_mul_comm]
    | zero => simp [openTrace]
    | add x z _ _ hx hz => rw [map_add, map_add, openTrace_add, mul_add, mul_add, hx, hz]
    | smul r x _ hx =>
      rw [map_smul, map_smul, openTrace_smul, smul_eq_mul, mul_left_comm, hx, mul_left_comm]

end JonesFitting
