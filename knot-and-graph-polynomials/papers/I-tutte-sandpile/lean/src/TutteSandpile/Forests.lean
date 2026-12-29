import TutteSandpile.Minor

/-!
# The number of forests lies in a Fitting ideal of the sandpile group (Theorem 3)

A mark is a vertex or an edge. A forest in which each component without a root carries one mark is
counted with the sign `+` for a vertex and `-` for an edge. Since a tree has one vertex more than edges,
the signed count is the number of forests. Cutting at the marks turns it into a sum of principal minors.
-/

open Finset

namespace TutteSandpile

section Marks

variable {V M R : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M] [CommRing R]

/-- The marks in `J` have disjoint supports, and these contain no vertex of `Z`. -/
def Adm (sup : M → Finset V) (Z : Finset V) (J : Finset M) : Prop :=
  (∀ μ ∈ J, Disjoint (sup μ) Z) ∧ (J : Set M).PairwiseDisjoint sup

open Classical in
/-- The sum over all admissible sets of `c` marks. -/
noncomputable def markSum (sup : M → Finset V) (coef : M → R) (D : Finset V → R) (Z : Finset V)
    (c : ℕ) : R :=
  ∑ J : Finset M with #J = c ∧ Adm sup Z J, (∏ μ ∈ J, coef μ) * D (Z ∪ J.biUnion sup)

omit [Fintype V] [Fintype M] in
theorem adm_insert {sup : M → Finset V} {Z : Finset V} {J : Finset M} {μ : M} (h : μ ∉ J) :
    Adm sup Z (insert μ J) ↔ Disjoint (sup μ) Z ∧ Adm sup (Z ∪ sup μ) J := by
  simp only [Adm, coe_insert, Set.pairwiseDisjoint_insert, mem_insert, forall_eq_or_imp, disjoint_union_right]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, fun ν hν => ⟨h2 ν hν, (h4 ν hν (by rintro rfl; exact h hν)).symm⟩, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun ν hν => (h2 ν hν).1⟩, h3, fun ν hν _ => (h2 ν hν).2.symm⟩

omit [Fintype V] in
open Classical in
theorem markSum_succ (sup : M → Finset V) (hsup : ∀ μ, (sup μ).Nonempty) (coef : M → R)
    (D : Finset V → R) (Z : Finset V) (c : ℕ) :
    ((c + 1 : ℕ) : R) * markSum sup coef D Z (c + 1) =
      ∑ μ, if Disjoint (sup μ) Z then coef μ * markSum sup coef D (Z ∪ sup μ) c else 0 := by
  have h1 : ((c + 1 : ℕ) : R) * markSum sup coef D Z (c + 1) =
      ∑ J : Finset M with #J = c + 1 ∧ Adm sup Z J, ∑ μ : M,
        if μ ∈ J then (∏ μ ∈ J, coef μ) * D (Z ∪ J.biUnion sup) else 0 := by
    rw [markSum, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [sum_ite_mem, univ_inter, sum_const, (mem_filter.1 hJ).2.1, nsmul_eq_mul]
  rw [h1, sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  rw [← sum_filter, filter_filter]
  split_ifs with hd
  · rw [markSum, mul_sum]
    have hnot : ∀ J, Adm sup (Z ∪ sup μ) J → μ ∉ J := fun J hJ hμ => by
      have := hJ.1 μ hμ
      rw [disjoint_union_right, disjoint_self_iff_empty] at this
      exact (hsup μ).ne_empty this.2
    refine sum_bij' (fun J _ => J.erase μ) (fun J _ => insert μ J) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [mem_filter, mem_univ, true_and] at hJ ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hJ
      rw [← insert_erase h3, adm_insert (notMem_erase _ _)] at h2
      exact ⟨by rw [card_erase_of_mem h3, h1]; rfl, h2.2⟩
    · intro J hJ
      simp only [mem_filter, mem_univ, true_and] at hJ ⊢
      have := hnot J hJ.2
      exact ⟨⟨by rw [card_insert_of_notMem this, hJ.1], (adm_insert this).2 ⟨hd, hJ.2⟩⟩, mem_insert_self _ _⟩
    · intro J hJ
      exact insert_erase (mem_filter.1 hJ).2.2
    · intro J hJ
      exact erase_insert (hnot J (mem_filter.1 hJ).2.2)
    · intro J hJ
      have h3 := (mem_filter.1 hJ).2.2
      rw [← mul_assoc, mul_prod_erase J coef h3, union_assoc, ← biUnion_insert, insert_erase h3]
  · refine sum_eq_zero fun J hJ => absurd ?_ hd
    simp only [mem_filter, mem_univ, true_and] at hJ
    exact hJ.1.2.1 μ hJ.2

omit [Fintype V] in
open Classical in
theorem markSum_zero (sup : M → Finset V) (coef : M → R) (D : Finset V → R) (Z : Finset V) :
    markSum sup coef D Z 0 = D Z := by
  have : (univ.filter fun J : Finset M => #J = 0 ∧ Adm sup Z J) = {∅} := by
    ext J
    simp only [mem_filter, mem_univ, true_and, card_eq_zero, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp [Adm]⟩⟩
  rw [markSum, this]; simp

end Marks

variable {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]

/-- The vertices of a mark: the vertex itself, or the ends of the edge. -/
def markSup (ends : E → Sym2 V) : V ⊕ E → Finset V
  | .inl v => {v}
  | .inr e => (ends e).toFinset

open Classical in
/-- The sign and weight of a mark: 1 for a vertex, minus the weight for an edge, 0 for a loop. -/
noncomputable def markCoef (ends : E → Sym2 V) (w : E → R) : V ⊕ E → R
  | .inl _ => 1
  | .inr e => if (ends e).IsDiag then 0 else -w e

section Recurrence

variable {ends : E → Sym2 V} {s t : E → V} (hst : ∀ e, ends e = s(s e, t e))
include hst

omit [Fintype V] hst in
theorem good_no_loop {A : Finset E} {Z : Finset V} (h : Good s t A Z) {e : E} (he : e ∈ A)
    (h1 : ∀ v ∉ Z, d ℚ s t e v = 0) : False := by
  have := congrFun (h (Pi.single e 1) (fun f hf => Pi.single_eq_of_ne (by rintro rfl; exact hf he) _)
    fun v hv => by rw [bd_single, h1 v hv, mul_zero]) e
  simp at this

open Classical in
theorem forests_succ (w : E → R) (Z : Finset V) (c : ℕ) :
    ((c + 1 : ℕ) : R) * forests s t w Z (c + 1) =
      ∑ μ, if Disjoint (markSup ends μ) Z then
        markCoef ends w μ * forests s t w (Z ∪ markSup ends μ) c else 0 := by
  rw [Fintype.sum_sum_type]
  have hv : ∀ v : V, (if Disjoint (markSup ends (Sum.inl v)) Z then
        markCoef ends w (Sum.inl v) * forests s t w (Z ∪ markSup ends (Sum.inl v)) c else 0) =
      ∑ A : Finset E with Good s t A Z ∧ #A + #Z + (c + 1) = Fintype.card V,
        if Free ends A Z v then ∏ e ∈ A, w e else 0 := by
    intro v
    simp only [markSup, markCoef, disjoint_singleton_left, one_mul]
    split_ifs with h
    · exact (sum_eq_zero fun A _ => ite_eq_right fun hf => absurd h (free_symm_nonmem hf)).symm
    · unfold forests
      rw [← sum_filter, filter_filter, union_comm, ← insert_eq]
      refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
      rw [good_insert hst h, card_insert_of_notMem h]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩
  have he : ∀ e : E, (if Disjoint (markSup ends (Sum.inr e)) Z then
        markCoef ends w (Sum.inr e) * forests s t w (Z ∪ markSup ends (Sum.inr e)) c else 0) =
      -∑ A : Finset E with Good s t A Z ∧ #A + #Z + (c + 1) = Fintype.card V,
        if e ∈ A ∧ Free ends A Z (s e) then ∏ e ∈ A, w e else 0 := by
    intro e
    have hsup : (ends e).toFinset = {s e, t e} := by ext x; simp [hst e]
    have hdiag : (ends e).IsDiag ↔ s e = t e := by simp [hst e]
    simp only [markSup, markCoef, hsup, hdiag]
    by_cases hl : s e = t e
    · simp only [hl, ite_true, zero_mul, ite_self]
      rw [eq_comm, neg_eq_zero]
      refine sum_eq_zero fun A hA => ite_eq_right fun hf => ?_
      exact (good_no_loop (mem_filter.1 hA).2.1 hf.1 fun v _ => by simp [d, hl]).elim
    by_cases hZ : s e ∉ Z ∧ t e ∉ Z
    · have hdis : Disjoint ({s e, t e} : Finset V) Z := by
        simp [hZ.1, hZ.2]
      have hcard : #(Z ∪ {s e, t e}) = #Z + 2 := by
        rw [card_union_of_disjoint hdis.symm, card_pair hl]
      rw [ite_eq_left hdis, ite_eq_right hl, neg_mul, forests, mul_sum, ← sum_filter, filter_filter]
      congr 1
      have hnot : ∀ A, Good s t A (Z ∪ {s e, t e}) → e ∉ A := fun A hA hm =>
        good_no_loop hA hm fun v hv => by
          simp only [mem_union, mem_insert, mem_singleton, not_or] at hv
          simp [d, hv.2.1, hv.2.2]
      refine sum_bij' (fun A _ => insert e A) (fun A _ => A.erase e) ?_ ?_ ?_ ?_ ?_
      · intro A hA
        simp only [mem_filter, mem_univ, true_and] at hA ⊢
        have hn := hnot A hA.1
        obtain ⟨h1, h2⟩ := (good_edge hst hn hl hZ.1 hZ.2).1 hA.1
        exact ⟨⟨h1, by rw [card_insert_of_notMem hn]; omega⟩, mem_insert_self _ _, h2⟩
      · intro A hA
        simp only [mem_filter, mem_univ, true_and] at hA ⊢
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hA
        have := card_erase_add_one h3
        refine ⟨(good_edge hst (notMem_erase e A) hl hZ.1 hZ.2).2 ?_, by omega⟩
        rw [insert_erase h3]; exact ⟨h1, h4⟩
      · intro A hA
        exact erase_insert (hnot A (mem_filter.1 hA).2.1)
      · intro A hA
        exact insert_erase (mem_filter.1 hA).2.2.1
      · intro A hA
        rw [prod_insert (hnot A (mem_filter.1 hA).2.1)]
    · rw [ite_eq_right (fun h => hZ (by simpa using h)), eq_comm, neg_eq_zero]
      refine sum_eq_zero fun A _ => ite_eq_right fun hf => absurd ?_ hZ
      exact ⟨free_symm_nonmem hf.2, free_symm_nonmem ((free_ends hst hf.1).1 hf.2)⟩
  rw [sum_congr rfl fun v _ => hv v, sum_congr rfl fun e _ => he e, sum_neg_distrib,
    sum_comm, sum_comm (s := (univ : Finset E)), ← sub_eq_add_neg, ← sum_sub_distrib, forests, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 hA).2
  have h3 := card_free hst h1 h2
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, h3,
    show (univ.filter fun e => e ∈ A ∧ Free ends A Z (s e)) = A.filter fun e => Free ends A Z (s e) by
      ext; simp]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end Recurrence

section Formula

variable {ends : E → Sym2 V}

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem markSup_nonempty (μ : V ⊕ E) : (markSup ends μ).Nonempty := by
  rcases μ with v | e
  · simp [markSup]
  · induction h : ends e with | _ a b => exact ⟨a, by simp [markSup, h]⟩

/-- The formula for forests over a domain of characteristic 0, by induction on the number of marks. -/
theorem forests_eq_markSum_of_charZero [IsDomain R] [CharZero R] {s t : E → V}
    (hst : ∀ e, ends e = s(s e, t e)) (w : E → R) (c : ℕ) : ∀ Z : Finset V,
    forests s t w Z c = markSum (markSup ends) (markCoef ends w) (fun Z => (redLap ends w Z).det) Z c := by
  classical
  induction c with
  | zero => intro Z; rw [markSum_zero, det_redLap hst]
  | succ c ih =>
    intro Z
    have h : ((c + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero c)
    apply mul_left_cancel₀ h
    rw [forests_succ hst, markSum_succ _ markSup_nonempty]
    exact sum_congr rfl fun μ _ => by rw [ih]

omit [Fintype V] [DecidableEq E] in
theorem map_det_redLap {S : Type*} [CommRing S] (f : R →+* S) (w : E → R) [Fintype V] (Z : Finset V) :
    f (redLap ends w Z).det = (redLap ends (fun e => f (w e)) Z).det := by
  rw [f.map_det]
  congr 1
  ext a b
  simp only [redLap, lap, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The formula for forests over every commutative ring. -/
theorem forests_eq_markSum {s t : E → V} (hst : ∀ e, ends e = s(s e, t e)) (w : E → R) (Z : Finset V)
    (c : ℕ) : forests s t w Z c =
      markSum (markSup ends) (markCoef ends w) (fun Z => (redLap ends w Z).det) Z c := by
  classical
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) w)
    (forests_eq_markSum_of_charZero hst (MvPolynomial.X (R := ℤ)) c Z)
  have hc : ∀ μ, MvPolynomial.eval₂Hom (Int.castRingHom R) w (markCoef ends MvPolynomial.X μ) =
      markCoef ends w μ := by
    rintro (v | e)
    · simp [markCoef]
    · simp only [markCoef]; split_ifs <;> simp
  simp only [forests, markSum, map_sum, map_prod, map_mul, hc, map_det_redLap] at h
  simpa [forests, markSum] using h

/-- For a root set, `N[c,0]` counts the forests with `c` components without a root. -/
theorem N_eq_forests {s t : E → V} (hst : ∀ e, ends e = s(s e, t e)) (w : E → R) {Z : Finset V}
    (hZ : IsRootSet ends Z) (c : ℕ) : N ends w c 0 = forests s t w Z c := by
  classical
  rw [N, forests]
  refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
  rw [good_rootSet_iff hst hZ, good_empty_iff hst, card_rootSet hZ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩

/-- **The forest formula** (Step 1 of the proof of Theorem 3): `N[c,0]` is a signed sum of principal
minors of the Laplacian. The sum is over all sets `J` of `c` vertices and edges (not loops) that are
pairwise disjoint and contain no root. -/
theorem N_eq_markSum (w : E → R) {Z : Finset V} (hZ : IsRootSet ends Z) (c : ℕ) :
    N ends w c 0 =
      markSum (markSup ends) (markCoef ends w) (fun Z => (redLap ends w Z).det) Z c := by
  have hst : ∀ e, ends e = s((ends e).out.1, (ends e).out.2) := fun e => (Quot.out_eq (ends e)).symm
  rw [N_eq_forests hst w hZ, forests_eq_markSum hst]

/-- **The matrix-tree theorem** for a graph with any number of components. -/
theorem matrix_tree (w : E → R) {Z : Finset V} (hZ : IsRootSet ends Z) :
    N ends w 0 0 = (redLap ends w Z).det := by
  classical
  rw [N_eq_markSum w hZ, markSum_zero]

omit [DecidableEq E] in
/-- A principal minor that omits `k` more vertices than `Z` lies in the `k`-th Fitting ideal. -/
theorem det_redLap_mem (w : E → R) {Z Z' : Finset V} (h : Z ⊆ Z') {k : ℕ} (hk : #Z' ≤ #Z + k) :
    (redLap ends w Z').det ∈ TauCeti.fittingIdeal R (Sandpile ends w Z) k := by
  classical
  nontriviality R
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _), Submodule.ker_mkQ,
    Module.finrank_fintype_fun_eq_card]
  have hc : ∀ Y : Finset V, Fintype.card {v // v ∉ Y} + #Y = Fintype.card V := fun Y => by
    have := Fintype.card_subtype_compl (fun v => v ∈ Y)
    simp only [Fintype.card_coe] at this
    have h2 := card_le_univ Y
    omega
  have h1 := hc Z
  have h2 := hc Z'
  refine Submodule.minorsIdeal_antitone _ (show _ ≤ Fintype.card {v // v ∉ Z'} by omega) ?_
  let i := (Fintype.equivFin {v // v ∉ Z'}).symm
  have := Matrix.det_submatrix_mem_minorsIdeal_range (redLap ends w Z)
    (fun a => (⟨(i a).1, fun hZ => (i a).2 (h hZ)⟩ : {v // v ∉ Z}))
    (fun a => (⟨(i a).1, fun hZ => (i a).2 (h hZ)⟩ : {v // v ∉ Z}))
  rwa [← Matrix.det_submatrix_equiv_self i]

/-- **Theorem 3.** For every finite graph with weights in a commutative ring, the weighted number
`N[c,0]` of forests with `c` more components than the graph lies in the Fitting ideal of index `2c` of
the sandpile group. -/
theorem forest_theorem (w : E → R) {Z : Finset V} (hZ : IsRootSet ends Z) (c : ℕ) :
    N ends w c 0 ∈ TauCeti.fittingIdeal R (Sandpile ends w Z) (2 * c) := by
  classical
  rw [N_eq_markSum w hZ, markSum]
  refine Ideal.sum_mem _ fun J hJ => Ideal.mul_mem_left _ _ (det_redLap_mem w subset_union_left ?_)
  have h1 : #(J.biUnion (markSup ends)) ≤ #J * 2 := card_biUnion_le_card_mul _ _ _ fun μ _ => by
    rcases μ with v | e
    · simp [markSup]
    · induction h : ends e with | _ a b =>
      have : (s(a, b) : Sym2 V).toFinset = {a, b} := by ext; simp
      simp only [markSup, h, this]; exact card_le_two
  have h2 := card_union_le Z (J.biUnion (markSup ends))
  have h3 := (mem_filter.1 hJ).2.1
  omega

omit [DecidableEq E] in
/-- The Fitting ideal of index `k` of the sandpile group is generated by the minors of size
`|V| - |Z| - k` of the reduced Laplacian, with any choice of rows and columns. -/
theorem fittingIdeal_eq_minors [Nontrivial R] (w : E → R) (Z : Finset V) (k : ℕ) :
    TauCeti.fittingIdeal R (Sandpile ends w Z) k = Ideal.span (Set.range fun rc :
      (Fin (Fintype.card {v // v ∉ Z} - k) → {v // v ∉ Z}) ×
        (Fin (Fintype.card {v // v ∉ Z} - k) → {v // v ∉ Z}) =>
      ((redLap ends w Z).submatrix rc.1 rc.2).det) := by
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _), Submodule.ker_mkQ,
    Module.finrank_fintype_fun_eq_card, Matrix.minorsIdeal_range_eq_span_det_submatrix]

/-- **Theorem 3 in terms of minors only.** A common divisor of all minors of size `|V| - |Z| - 2c` of the
reduced Laplacian divides `N[c,0]`. -/
theorem dvd_N_of_dvd_minors [Nontrivial R] (w : E → R) {Z : Finset V} (hZ : IsRootSet ends Z) (c : ℕ) (a : R)
    (h : ∀ r s : Fin (Fintype.card {v // v ∉ Z} - 2 * c) → {v // v ∉ Z},
      a ∣ ((redLap ends w Z).submatrix r s).det) : a ∣ N ends w c 0 := by
  have h1 := forest_theorem w hZ c
  rw [fittingIdeal_eq_minors] at h1
  refine Ideal.mem_span_singleton.1 (Ideal.span_le.2 ?_ h1)
  rintro _ ⟨⟨r, s⟩, rfl⟩
  exact Ideal.mem_span_singleton.2 (h r s)

end Formula

end TutteSandpile
