import Weighted.Gen
import Weighted.NormalForm
import Weighted.PathSum

/-!
# The closed curves of a picture made of cups and caps

The picture has `n + 1` vertical positions and `k` levels. At level `m` it has either `n + 1`
vertical lines, or the turn-back at the positions `i m`, `i m + 1`: a cap, a cup, and vertical lines
at the other positions. Top and bottom are joined by `n + 1` further lines. Every point below lies on
two of these arcs, so the classes of points joined by arcs are the closed curves.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb

namespace Weighted

variable {k n : ℕ}

/-- The arcs of the closed picture. A point is a position and a height between `0` and `k`; the
turn-back is used at the levels with `b m = true`. -/
inductive Arc (i : Fin k → Fin n) (b : Fin k → Bool) :
    Fin (n + 1) × Fin (k + 1) → Fin (n + 1) × Fin (k + 1) → Prop
  | line (p : Fin (n + 1)) (m : Fin k)
      (h : b m = false ∨ (p ≠ (i m).castSucc ∧ p ≠ (i m).succ)) : Arc i b (p, m.castSucc) (p, m.succ)
  | cap (m : Fin k) (h : b m = true) :
      Arc i b ((i m).castSucc, m.castSucc) ((i m).succ, m.castSucc)
  | cup (m : Fin k) (h : b m = true) : Arc i b ((i m).castSucc, m.succ) ((i m).succ, m.succ)
  | close (p : Fin (n + 1)) : Arc i b (p, 0) (p, Fin.last k)

/-- The number of closed curves of the closed picture. -/
noncomputable def curves (i : Fin k → Fin n) (b : Fin k → Bool) : ℕ := Nat.card (Quot (Arc i b))

theorem curves_pos (i : Fin k → Fin n) (b : Fin k → Bool) : 0 < curves i b := by
  have : Nonempty (Quot (Arc i b)) := ⟨Quot.mk _ (0, 0)⟩
  exact Nat.card_pos

/-! ### Counting the curves with a trace

Give every curve one of two colours. The number of ways is the trace of a product of matrices. -/

/-- `1` if the two values agree, else `0`. -/
def eqv (K : Type) [CommRing K] (a b : Bool) : K := if a = b then 1 else 0

/-- The representation of the Temperley-Lieb algebra at loop value `2` in which a cup and a cap
both say that the two ends have the same colour. -/
def colourRep (K : Type) [CommRing K] (n : ℕ) : TemperleyLieb K 2 n →ₐ[K] Matrix (Fin n → Bool) (Fin n → Bool) K :=
  lift (fun i => gen (eqv K) (eqv K) ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
    (fun i => gen_mul_self _ _ 2 (by simp [eqv]) (by simp [Fin.ext_iff]))
    (fun {i j} h => by
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      simp only at h ⊢
      rcases h with rfl | rfl
      · refine (gen_zigzag_left (eqv K) (eqv K) 1 (fun x y z => ?_) ?_ ?_ ?_).trans (one_smul _ _)
        · cases x <;> cases y <;> simp [eqv]
        all_goals (simp only [ne_eq, Fin.ext_iff]; omega)
      · refine (gen_zigzag_right (eqv K) (eqv K) 1 (fun x y z => ?_) ?_ ?_ ?_).trans (one_smul _ _)
        · cases x <;> cases y <;> simp [eqv]
        all_goals (simp only [ne_eq, Fin.ext_iff]; omega))
    (fun {i j} h => by
      apply gen_mul_gen_comm <;> simp [Fin.ext_iff] <;> omega)

variable (K : Type) [CommRing K]

theorem colourRep_eg (i : Fin n) :
    colourRep K (n + 1) (eg 2 i) = gen (eqv K) (eqv K) i.castSucc i.succ := by
  rw [colourRep, lift_e]; rfl

theorem colourRep_strandIncl (x : TemperleyLieb K 2 (n + 1)) :
    colourRep K (n + 2) (strandIncl x) =
      extendLast (α := fun _ : Fin (n + 2) => Bool) (colourRep K (n + 1) x) := by
  have h : (colourRep K (n + 2)).comp strandIncl =
      (extendLast (α := fun _ : Fin (n + 2) => Bool)).comp (colourRep K (n + 1)) :=
    hom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, strandIncl_e]
      rw [colourRep_eg (n := n + 1), colourRep_eg (n := n), ← gen_castSucc]
      rfl
  exact DFunLike.congr_fun h x

/-- The trace of the representation above. -/
def colourTrace (K : Type) [CommRing K] (n : ℕ) : TemperleyLieb K 2 n →ₗ[K] K :=
  traceLinearMap (Fin n → Bool) K K ∘ₗ (colourRep K n).toLinearMap

theorem colourTrace_apply (x : TemperleyLieb K 2 n) : colourTrace K n x = trace (colourRep K n x) := rfl

theorem isMarkovTrace_colourTrace : IsMarkovTrace K 2 (colourTrace K) where
  map_one n := by simp [colourTrace_apply, Matrix.trace_one]
  map_mul_comm n x y := by simp only [colourTrace_apply, map_mul]; exact trace_mul_comm _ _
  map_strandIncl n x := by
    rw [colourTrace_apply, colourRep_strandIncl, trace_extendLast_bool, colourTrace_apply]
  map_strandIncl_mul_e_last n x := by
    rw [colourTrace_apply, map_mul, colourRep_strandIncl, colourTrace_apply]
    have := colourRep_eg K (Fin.last n)
    rw [eg] at this
    rw [this]
    exact trace_extendLast_mul_gen (eqv K) (eqv K)
      (fun y y' => by cases y <;> cases y' <;> simp [eqv]) _

theorem gen_eqv_apply (j k : Fin n) (s u : Fin n → Bool) : gen (eqv K) (eqv K) j k s u =
    if (∀ l, l ≠ j ∧ l ≠ k → s l = u l) ∧ s j = s k ∧ u j = u k then 1 else 0 := by
  rw [gen_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, eqv, ite_and]
  split_ifs <;> simp_all

/-- The trace of a picture counts the colourings of its closed curves with two colours. -/
theorem colourTrace_eq (i : Fin k → Fin n) (b : Fin k → Bool) :
    colourTrace K (n + 1) (prodE 2 (pick i b)) = 2 ^ curves i b := by
  classical
  have h1 : colourRep K (n + 1) (prodE 2 (pick i b)) =
      (List.ofFn fun m => if b m then gen (eqv K) (eqv K) (i m).castSucc (i m).succ else 1).prod := by
    rw [prodE, map_list_prod, List.map_map, prod_map_pick]
    simp only [Function.comp_apply, colourRep_eg]
  rw [colourTrace_apply, h1, trace_prod_ofFn]
  have h2 : ∀ σ : Fin (k + 1) → Fin (n + 1) → Bool,
      (if σ 0 = σ (Fin.last k) then ∏ m, (if b m then gen (eqv K) (eqv K) (i m).castSucc (i m).succ else 1 :
        Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) K) (σ m.castSucc) (σ m.succ) else 0) =
      if ∀ x y, Arc i b x y → σ x.2 x.1 = σ y.2 y.1 then 1 else 0 := by
    intro σ
    have h3 : ∀ m, (if b m then gen (eqv K) (eqv K) (i m).castSucc (i m).succ else 1 :
        Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) K) (σ m.castSucc) (σ m.succ) =
        if (∀ p, (b m = false ∨ (p ≠ (i m).castSucc ∧ p ≠ (i m).succ)) →
            σ m.castSucc p = σ m.succ p) ∧
          (b m = true → σ m.castSucc (i m).castSucc = σ m.castSucc (i m).succ ∧
            σ m.succ (i m).castSucc = σ m.succ (i m).succ) then 1 else 0 := by
      intro m
      cases hb : b m
      · simp [Matrix.one_apply, funext_iff]
      · simp only [ite_true, gen_eqv_apply]
        simp
    simp only [h3]
    rw [Finset.prod_ite_zero, Finset.prod_const_one, ← ite_and]
    congr 1
    refine propext ⟨?_, fun h => ⟨funext fun p => h _ _ (Arc.close p), fun m _ =>
      ⟨fun p hp => h _ _ (Arc.line p m hp), fun hb => ⟨h _ _ (Arc.cap m hb), h _ _ (Arc.cup m hb)⟩⟩⟩⟩
    rintro ⟨h0, h⟩ x y (⟨p, m, hp⟩ | ⟨m, hb⟩ | ⟨m, hb⟩ | ⟨p⟩)
    · exact (h m (mem_univ _)).1 p hp
    · exact ((h m (mem_univ _)).2 hb).1
    · exact ((h m (mem_univ _)).2 hb).2
    · exact congrFun h0 p
  simp only [h2]
  rw [Finset.sum_boole]
  have h4 := card_respecting (Arc i b) Bool
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h4
  rw [curves, show (2 : K) ^ Nat.card (Quot (Arc i b)) = ((2 ^ Nat.card (Quot (Arc i b)) : ℕ) : K) by
    push_cast; rfl, ← h4, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  refine Nat.card_congr ⟨fun σ => ⟨fun x => σ.1 x.2 x.1, σ.2⟩,
    fun f => ⟨fun m p => f.1 (p, m), f.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- **The trace of a picture is the loop value to the number of closed curves**, for every Markov
trace on the Temperley-Lieb algebras over any commutative ring. -/
theorem trace_eq_pow_curves (i : Fin k → Fin n) (b : Fin k → Bool) (R : Type) [CommRing R] (δ : R)
    (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (htr : IsMarkovTrace R δ tr) :
    tr (n + 1) (prodE δ (pick i b)) = δ ^ curves i b := by
  obtain ⟨m, hm⟩ := exists_trace_eq_pow n (pick i b)
  have h := hm ℚ 2 _ (isMarkovTrace_colourTrace ℚ)
  rw [colourTrace_eq] at h
  have : curves i b = m := by
    have h' : 2 ^ curves i b = 2 ^ m := by exact_mod_cast h
    exact Nat.pow_right_injective le_rfl h'
  rw [this]
  exact hm R δ tr htr

end Weighted
