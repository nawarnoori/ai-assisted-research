import TutteSandpile.Forests
import TauCeti.RingTheory.FittingIdeal.SmithNormalForm
import TauCeti.Algebra.BigOperators.Fin

/-!
# Theorem 3 in terms of invariant factors, and for simple graphs
-/

open Finset

namespace TutteSandpile

section Diagonal

variable {R : Type*} [CommRing R]

/-- If `d 0 ∣ d 1 ∣ …`, the Fitting ideal of index `k` of the sum of the modules `R / d i` is generated
by the product of all `d i` except the last `k`. -/
theorem fittingIdeal_diag [Nontrivial R] {r : ℕ} (d : Fin r → R) (hd : ∀ i j, i ≤ j → d i ∣ d j) {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] (φ : (Fin r → R) →ₗ[R] M)
    (hφ : Function.Surjective φ) (hker : ∀ x, φ x = 0 ↔ ∀ i, d i ∣ x i) (k : ℕ) :
    TauCeti.fittingIdeal R M k = Ideal.span {∏ i : Fin (r - k), d (Fin.castLE (Nat.sub_le r k) i)} := by
  classical
  have h1 : LinearMap.ker φ = Submodule.span R (Set.range fun i => d i • Pi.basisFun R (Fin r) i) := by
    apply le_antisymm
    · intro x hx
      choose y hy using (hker x).1 hx
      have : x = ∑ i, y i • (d i • Pi.basisFun R (Fin r) i) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, hy j, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hker _).2 fun j => ?_
      by_cases h : j = i
      · subst h; simp
      · simp [h]
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ, h1, Module.Basis.minorsIdeal_span_smul,
    Module.finrank_fin_fun]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨e, rfl⟩
    exact Ideal.mem_span_singleton.2
      (Fin.prod_castLE_dvd_prod_of_injective (fun i j => hd i j) (Nat.sub_le r k) e.injective)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨⟨Fin.castLE (Nat.sub_le r k), Fin.castLE_injective _⟩, rfl⟩

/-- The same for the group `ℤ/h₁ ⊕ ⋯ ⊕ ℤ/h_r` with `h₁ ∣ ⋯ ∣ h_r`. The value `h i = 0` gives a copy
of `ℤ`. -/
theorem fittingIdeal_zmod {r : ℕ} (h : Fin r → ℕ) (hd : ∀ i j, i ≤ j → h i ∣ h j) {M : Type*}
    [AddCommGroup M] [Module.Finite ℤ M] (e : M ≃+ ((i : Fin r) → ZMod (h i))) (k : ℕ) :
    TauCeti.fittingIdeal ℤ M k =
      Ideal.span {((∏ i : Fin (r - k), h (Fin.castLE (Nat.sub_le r k) i) : ℕ) : ℤ)} := by
  let ψ : (Fin r → ℤ) →ₗ[ℤ] ((i : Fin r) → ZMod (h i)) :=
    LinearMap.pi fun i => (Int.castAddHom (ZMod (h i))).toIntLinearMap.comp (LinearMap.proj i)
  have hψ : Function.Surjective ψ := fun y => by
    choose x hx using fun i => ZMod.intCast_surjective (y i)
    exact ⟨x, funext hx⟩
  have := fittingIdeal_diag (fun i => (h i : ℤ)) (fun i j hij => Int.natCast_dvd_natCast.2 (hd i j hij))
    (e.symm.toIntLinearEquiv.toLinearMap.comp ψ) (e.symm.surjective.comp hψ) (fun x => by
      have : (e.symm.toIntLinearEquiv.toLinearMap.comp ψ) x = e.symm (ψ x) := rfl
      rw [this, EmbeddingLike.map_eq_zero_iff, funext_iff]
      exact forall_congr' fun i => ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (h i)) k
  rw [this]; push_cast; rfl

end Diagonal

section Integers

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Theorem 3 with invariant factors.** If the sandpile group is `ℤ/h₁ ⊕ ⋯ ⊕ ℤ/h_r` with
`h₁ ∣ ⋯ ∣ h_r`, then the product of all `h i` except the last `2c` divides `N[c,0]`. -/
theorem prod_dvd_N (ends : E → Sym2 V) (w : E → ℤ) {Z : Finset V} (hZ : IsRootSet ends Z) {r : ℕ}
    (h : Fin r → ℕ) (hd : ∀ i j, i ≤ j → h i ∣ h j)
    (e : Sandpile ends w Z ≃+ ((i : Fin r) → ZMod (h i))) (c : ℕ) :
    ((∏ i : Fin (r - 2 * c), h (Fin.castLE (Nat.sub_le r (2 * c)) i) : ℕ) : ℤ) ∣ N ends w c 0 := by
  have := forest_theorem w hZ c
  rwa [fittingIdeal_zmod h hd e, Ideal.mem_span_singleton] at this

/-- **Theorem 3 at one number `p`.** If the sandpile group maps onto `(ℤ/p)^d`, then `p^(d-2c)` divides
`N[c,0]`. For a prime `p` the largest such `d` is the number of generators that the group needs at `p`. -/
theorem pow_dvd_N (ends : E → Sym2 V) (w : E → ℤ) {Z : Finset V} (hZ : IsRootSet ends Z) {p d : ℕ}
    (f : Sandpile ends w Z →+ (Fin d → ZMod p)) (hf : Function.Surjective f) (c : ℕ) :
    (p : ℤ) ^ (d - 2 * c) ∣ N ends w c 0 := by
  have : Module.Finite ℤ (Fin d → ZMod p) := Module.Finite.of_surjective f.toIntLinearMap hf
  have h1 := TauCeti.fittingIdeal_le_of_surjective (q := f.toIntLinearMap) hf (2 * c)
    (forest_theorem w hZ c)
  rw [fittingIdeal_zmod (fun _ : Fin d => p) (fun _ _ _ => dvd_rfl) (AddEquiv.refl _),
    Ideal.mem_span_singleton] at h1
  simpa using h1

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- In a connected graph any single vertex is a root set. -/
theorem isRootSet_singleton {ends : E → Sym2 V} (h : ∀ u v, conn ends univ u v) (z : V) :
    IsRootSet ends {z} := fun v => ⟨z, ⟨mem_singleton_self z, h v z⟩, fun _ hy => mem_singleton.1 hy.1⟩

omit [DecidableEq V] [DecidableEq E] in
/-- Every graph has a root set. -/
theorem exists_isRootSet (ends : E → Sym2 V) : ∃ Z, IsRootSet ends Z := by
  classical
  refine ⟨univ.filter fun v => Quotient.out (Quotient.mk (conn ends univ) v) = v, fun v => ?_⟩
  refine ⟨Quotient.out (Quotient.mk (conn ends univ) v), ⟨by simp, ?_⟩, ?_⟩
  · exact (conn ends univ).symm (Quotient.mk_out v)
  · rintro y ⟨hy, hc⟩
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [← hy]; congr 1; exact (Quotient.sound hc).symm

omit [DecidableEq V] [DecidableEq E] in
/-- Renaming the edges does not change `N`. -/
theorem N_comp_equiv {E' R : Type*} [Fintype E'] [CommRing R] (ends : E → Sym2 V) (w : E → R)
    (e : E' ≃ E) (c m : ℕ) : N (ends ∘ e) (w ∘ e) c m = N ends w c m := by
  classical
  have hconn : ∀ A : Finset E', conn (ends ∘ e) A = conn ends (A.map e.toEmbedding) := by
    intro A
    have : (fun u v => ∃ x ∈ A, (ends ∘ e) x = s(u, v)) =
        fun u v => ∃ x ∈ A.map e.toEmbedding, ends x = s(u, v) := by
      ext u v; simp only [mem_map, Function.comp_apply]
      exact ⟨fun ⟨x, h1, h2⟩ => ⟨e x, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, h3⟩, h2⟩ => ⟨x, h1, by rw [← h2, ← h3]; rfl⟩⟩
    simp only [conn, this]
  have hcomps : ∀ A : Finset E', comps (ends ∘ e) A = comps ends (A.map e.toEmbedding) := by
    intro A; rw [comps, hconn, comps]
  rw [N, N]
  refine sum_bij' (fun A _ => A.map e.toEmbedding) (fun A _ => A.map e.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simpa [hcomps] using hA
  · intro A hA
    simpa [hcomps, map_map] using hA
  · intro A _; simp [map_map]
  · intro A _; simp [map_map]
  · intro A _; simp

end Integers

section Simple

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges of a simple graph as a map to pairs of vertices. -/
abbrev simpleEnds : G.edgeSet → Sym2 V := Subtype.val

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem reachable_iff_conn (A : Finset G.edgeSet) (u v : V) :
    (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).Reachable u v ↔
      conn (simpleEnds G) A u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact (conn _ _).refl u
    | tail _ h ih =>
      rw [SimpleGraph.fromEdgeSet_adj] at h
      obtain ⟨⟨e, he, h1⟩, -⟩ := h
      exact (conn _ _).trans ih (Relation.EqvGen.rel _ _ ⟨e, he, h1⟩)
  · intro h
    rw [← SimpleGraph.reachable_iff_reflTransGen]
    change Relation.EqvGen _ u v at h
    induction h with
    | rel x y h =>
      obtain ⟨e, he, h1⟩ := h
      refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, he, h1⟩, ?_⟩)
      have := e.2
      simp only [simpleEnds] at h1
      rw [h1] at this
      exact G.ne_of_adj this
    | refl x => exact SimpleGraph.Reachable.refl x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem comps_eq_card (A : Finset G.edgeSet) : comps (simpleEnds G) A =
    Nat.card (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).ConnectedComponent := by
  refine Nat.card_congr (Quot.congr (Equiv.refl V) fun u v => ?_)
  exact (reachable_iff_conn G A u v).symm

/-- Nullity 0 means that the edges form an acyclic graph in the sense of Mathlib. -/
theorem nullity_zero_iff_isAcyclic (A : Finset G.edgeSet) :
    #A + comps (simpleEnds G) A = Fintype.card V ↔
      (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).IsAcyclic := by
  classical
  set H := SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet)) with hH
  have hE : H.edgeSet = Subtype.val '' (A : Set G.edgeSet) := by
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ h
    exact G.not_isDiag_of_mem_edgeSet e.2 h
  constructor
  · intro h
    have hst : ∀ e, simpleEnds G e = s((simpleEnds G e).out.1, (simpleEnds G e).out.2) :=
      fun e => (Quot.out_eq _).symm
    have hg := (good_empty_iff hst A).2 h
    rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
    intro f hf
    rw [hE] at hf
    obtain ⟨e, he, rfl⟩ := hf
    by_contra hb
    have hb' : ¬ H.IsBridge s((simpleEnds G e).out.1, (simpleEnds G e).out.2) := by rwa [← hst e]
    rw [SimpleGraph.isBridge_iff, not_not] at hb'
    have hle : H.deleteEdges {s((simpleEnds G e).out.1, (simpleEnds G e).out.2)} ≤
        SimpleGraph.fromEdgeSet (Subtype.val '' ((A.erase e : Finset G.edgeSet) : Set G.edgeSet)) := by
      intro u v huv
      rw [SimpleGraph.deleteEdges_adj, hH, SimpleGraph.fromEdgeSet_adj, ← hst e] at huv
      obtain ⟨⟨⟨f, hf, h1⟩, h2⟩, h3⟩ := huv
      refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨f, ?_, h1⟩, h2⟩
      simp only [coe_erase]
      refine ⟨hf, fun h4 => h3 ?_⟩
      rw [Set.mem_singleton_iff] at h4
      rw [← h1, h4]; rfl
    have hc := (reachable_iff_conn G _ _ _).1 (hb'.mono hle)
    obtain ⟨x, hx, hbd⟩ := exists_path ℚ hst hc
    have h0 := congrFun (hg (x + Pi.single e (-1)) (fun f hf => by
      have h5 : f ≠ e := by rintro rfl; exact hf he
      have h6 : f ∉ A.erase e := fun h => hf (mem_of_mem_erase h)
      rw [Pi.add_apply, hx f h6, Pi.single_eq_of_ne h5, add_zero]) (fun v _ => by
      rw [bd_add, hbd, bd_single, d]; ring)) e
    rw [Pi.add_apply, hx e (notMem_erase e A), Pi.single_eq_same] at h0
    norm_num at h0
  · intro h
    have := h.ncard_edgeSet_add_card_connectedComponent
    rw [hE, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      ← comps_eq_card, Nat.card_eq_fintype_card] at this
    exact this

/-- For weights 1 the Laplacian is the one of Mathlib. -/
theorem lap_eq_lapMatrix (R : Type*) [CommRing R] :
    lap (simpleEnds G) (fun _ => (1 : R)) = G.lapMatrix R := by
  classical
  ext u v
  rw [lap, Matrix.of_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl, Matrix.diagonal_apply_eq, ite_eq_right (G.loopless.irrefl u), sub_zero,
      ← G.card_incidenceFinset_eq_degree, sum_const, nsmul_one]
    congr 1
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext e
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.1⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, G.not_isDiag_of_mem_edgeSet h1⟩⟩
  · rw [ite_eq_right h, Matrix.diagonal_apply_ne _ h, zero_sub]
    congr 1
    by_cases h1 : G.Adj u v
    · rw [ite_eq_left h1]
      rw [sum_filter]
      refine (sum_eq_single (⟨s(u, v), h1⟩ : G.edgeSet) (fun e _ he =>
        ite_eq_right fun h2 => he (Subtype.ext h2)) (fun h2 => absurd (mem_univ _) h2)).trans ?_
      simp
    · rw [ite_eq_right h1]
      rw [sum_filter]
      refine sum_eq_zero fun e _ => ite_eq_right fun h3 => absurd ?_ h1
      have h2 := e.2
      rw [show (e : Sym2 V) = s(u, v) from h3] at h2
      exact h2

omit [DecidableEq V] in
/-- The cokernel only depends on which rows and columns are removed, not on how they are named. -/
theorem fitting_congr (M : Matrix V V ℤ) (P Q : V → Prop) [i : Fintype {v // P v}] [j : Fintype {v // Q v}]
    (h : P = Q) (k : ℕ) :
    TauCeti.fittingIdeal ℤ (({v // P v} → ℤ) ⧸ LinearMap.range
      (M.submatrix Subtype.val Subtype.val : Matrix {v // P v} {v // P v} ℤ).mulVecLin) k =
    TauCeti.fittingIdeal ℤ (({v // Q v} → ℤ) ⧸ LinearMap.range
      (M.submatrix Subtype.val Subtype.val : Matrix {v // Q v} {v // Q v} ℤ).mulVecLin) k := by
  subst h
  obtain rfl : i = j := Subsingleton.elim _ _
  rfl

open Classical in
/-- **Theorem 3 for simple graphs in the language of Mathlib.** `G` is a connected simple graph and `z` a
vertex. The number of acyclic sets of edges with `c + 1` components lies in the Fitting ideal of index
`2c` of the cokernel of the Laplacian matrix without row and column `z`. -/
theorem forest_theorem_simple (hG : G.Connected) (z : V) (c : ℕ) :
    ((#{A : Finset G.edgeSet |
        (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).IsAcyclic ∧
        Nat.card (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).ConnectedComponent =
          c + 1} : ℕ) : ℤ) ∈
      TauCeti.fittingIdeal ℤ (({v // v ≠ z} → ℤ) ⧸
        LinearMap.range ((G.lapMatrix ℤ).submatrix Subtype.val Subtype.val :
          Matrix {v // v ≠ z} {v // v ≠ z} ℤ).mulVecLin) (2 * c) := by
  have hconn : ∀ u v, conn (simpleEnds G) univ u v := by
    intro u v
    rw [← reachable_iff_conn]
    have : SimpleGraph.fromEdgeSet (Subtype.val '' ((univ : Finset G.edgeSet) : Set G.edgeSet)) = G := by
      ext a b
      rw [SimpleGraph.fromEdgeSet_adj]
      simp only [coe_univ, Set.image_univ, Subtype.range_coe, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩
    rw [this]; exact hG.preconnected u v
  have hcomp := card_rootSet (isRootSet_singleton hconn z)
  rw [card_singleton] at hcomp
  have h := forest_theorem (fun _ => (1 : ℤ)) (isRootSet_singleton hconn z) c
  rw [fitting_congr _ (fun v => v ≠ z) (fun v => v ∉ ({z} : Finset V)) (by ext; simp), ← lap_eq_lapMatrix]
  have key : N (simpleEnds G) (fun _ => (1 : ℤ)) c 0 = ((#{A : Finset G.edgeSet |
        (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).IsAcyclic ∧
        Nat.card (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).ConnectedComponent =
          c + 1} : ℕ) : ℤ) := by
    rw [N, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr (filter_congr fun A _ => ?_) fun A _ => by simp
    rw [← nullity_zero_iff_isAcyclic, ← comps_eq_card, ← hcomp, add_zero, and_comm, add_comm c]
  rw [key] at h
  exact h

end Simple

end TutteSandpile
