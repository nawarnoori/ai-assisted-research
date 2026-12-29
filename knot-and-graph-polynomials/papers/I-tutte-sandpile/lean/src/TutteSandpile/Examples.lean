import TutteSandpile.Complete

/-!
# Two graphs, computed by the Lean kernel

`countConn` counts connected edge sets with a given number of edges by deleting and contracting one edge
after the other. `countConn_eq` proves that it does this for every graph. The kernel evaluates it for
the complete graph with 5 vertices and for the graph `Y` with 7 vertices and 14 edges.
-/

open Finset

namespace TutteSandpile

/-- The function behind `countConn`. The first argument bounds the length of the list; it only serves to
make the recursion one that the kernel can evaluate. -/
def countAux : ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | _, [], r, k => if r = 1 ∧ k = 0 then 1 else 0
  | 0, _ :: _, _, _ => 0
  | _ + 1, _ :: _, r, 0 => if r = 1 then 1 else 0
  | n + 1, (a, b) :: l, r, k + 1 => countAux n l r (k + 1) +
      if a = b then countAux n l r k
      else countAux n (l.map fun q => (if q.1 = a then b else q.1, if q.2 = a then b else q.2)) (r - 1) k

/-- The number of ways to choose `k` edges from the list such that they connect `r` vertices. An edge is a
pair of vertex names. The number is computed by leaving out the first edge or contracting it. After the
contraction its first end has the name of its second end. -/
def countConn (l : List (ℕ × ℕ)) (r k : ℕ) : ℕ := countAux l.length l r k

theorem countConn_nil (r k : ℕ) : countConn [] r k = if r = 1 ∧ k = 0 then 1 else 0 := by
  simp [countConn, countAux]

theorem countConn_zero (e : ℕ × ℕ) (l : List (ℕ × ℕ)) (r : ℕ) :
    countConn (e :: l) r 0 = if r = 1 then 1 else 0 := by
  simp [countConn, countAux]

theorem countConn_succ (a b : ℕ) (l : List (ℕ × ℕ)) (r k : ℕ) :
    countConn ((a, b) :: l) r (k + 1) = countConn l r (k + 1) + if a = b then countConn l r k
      else countConn (l.map fun q => (if q.1 = a then b else q.1, if q.2 = a then b else q.2)) (r - 1) k := by
  simp only [countConn, List.length_cons, countAux, List.length_map]

section Correct

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Vertices with the same label, joined by the edges of `A`, form one component. It is stated with
functions that are constant on labels and edges. -/
def Tot (s t : E → V) (lab : V → ℕ) (A : Finset E) : Prop :=
  ∀ h : V → Prop, (∀ x y, lab x = lab y → h x = h y) → (∀ e ∈ A, h (s e) = h (t e)) → ∀ x y, h x = h y

/-- The labels after contraction of an edge from label `a` to label `b`. -/
def relab (lab : V → ℕ) (a b : ℕ) (v : V) : ℕ := if lab v = a then b else lab v

omit [Fintype V] [DecidableEq V] in
theorem tot_insert (s t : E → V) (lab : V → ℕ) (A : Finset E) (e : E) :
    Tot s t lab (insert e A) ↔ Tot s t (relab lab (lab (s e)) (lab (t e))) A := by
  have key : ∀ h : V → Prop, ((∀ x y, lab x = lab y → h x = h y) ∧ h (s e) = h (t e)) ↔
      ∀ x y, relab lab (lab (s e)) (lab (t e)) x = relab lab (lab (s e)) (lab (t e)) y → h x = h y := by
    intro h
    constructor
    · rintro ⟨h1, h2⟩ x y hxy
      unfold relab at hxy
      split_ifs at hxy with hx hy hy
      · exact (h1 _ _ hx).trans (h1 _ _ hy).symm
      · exact (h1 _ _ hx).trans (h2.trans (h1 _ _ hxy))
      · exact (h1 _ _ hxy).trans (h2.symm.trans (h1 _ _ hy).symm)
      · exact h1 _ _ hxy
    · intro h1
      exact ⟨fun x y hxy => h1 x y (by simp [relab, hxy]), h1 _ _ (by simp [relab])⟩
  constructor
  · intro H h h1 h2
    obtain ⟨h3, h4⟩ := (key h).2 h1
    exact H h h3 fun f hf => by
      rcases mem_insert.1 hf with rfl | hf
      · exact h4
      · exact h2 f hf
  · intro H h h1 h2
    exact H h ((key h).1 ⟨h1, h2 e (mem_insert_self _ _)⟩) fun f hf => h2 f (mem_insert_of_mem hf)

omit [DecidableEq V] [DecidableEq E] in
theorem tot_empty [Nonempty V] (s t : E → V) (lab : V → ℕ) : Tot s t lab ∅ ↔ #(univ.image lab) = 1 := by
  classical
  constructor
  · intro H
    let x := Classical.arbitrary V
    have h := H (fun v => lab v = lab x) (fun a b hab => by simp only [hab]) (by simp)
    rw [card_eq_one]
    refine ⟨lab x, ?_⟩
    ext n
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨v, hv⟩ => hv ▸ ((h v x).mpr rfl), fun hn => ⟨x, hn.symm⟩⟩
  · intro H h h1 _ x y
    obtain ⟨n, hn⟩ := card_eq_one.1 H
    have : ∀ v, lab v = n := fun v => by
      have : lab v ∈ univ.image lab := mem_image_of_mem _ (mem_univ v)
      rwa [hn, mem_singleton] at this
    exact h1 x y ((this x).trans (this y).symm)

omit [DecidableEq V] in
theorem card_relab (lab : V → ℕ) (u v : V) (h : lab u ≠ lab v) :
    #(univ.image (relab lab (lab u) (lab v))) = #(univ.image lab) - 1 := by
  have : univ.image (relab lab (lab u) (lab v)) = (univ.image lab).erase (lab u) := by
    ext n
    simp only [mem_image, mem_univ, true_and, mem_erase, relab]
    constructor
    · rintro ⟨x, rfl⟩
      split_ifs with hx
      · exact ⟨h.symm, v, rfl⟩
      · exact ⟨hx, x, rfl⟩
    · rintro ⟨hn, x, rfl⟩
      exact ⟨x, by simp [hn]⟩
  rw [this, card_erase_of_mem (mem_image_of_mem _ (mem_univ u))]

omit [DecidableEq V] in
open Classical in
/-- `countConn` counts what it should, for every graph, list of edges and labels. -/
theorem countConn_eq [Nonempty V] (s t : E → V) : ∀ (l : List E) (_ : l.Nodup) (lab : V → ℕ) (k : ℕ),
    countConn (l.map fun e => (lab (s e), lab (t e))) #(univ.image lab) k =
      #{A ∈ powersetCard k l.toFinset | Tot s t lab A} := by
  intro l
  induction l with
  | nil =>
    intro _ lab k
    rcases k with _ | k
    · simp [countConn_nil, filter_singleton, tot_empty, apply_ite]
    · rw [List.toFinset_nil, powersetCard_eq_empty.2 (by simp)]
      simp [countConn_nil]
  | cons e l ih =>
    intro hl lab k
    obtain ⟨he, hl⟩ := List.nodup_cons.1 hl
    rcases k with _ | k
    · simp [countConn_zero, filter_singleton, tot_empty, apply_ite]
    rw [List.toFinset_cons, powersetCard_succ_insert (by simpa using he), filter_union,
      card_union_of_disjoint]
    · rw [List.map_cons, countConn_succ, ih hl]
      congr 1
      have h1 : #{A ∈ (powersetCard k l.toFinset).image (insert e) | Tot s t lab A} =
          #{A ∈ powersetCard k l.toFinset | Tot s t (relab lab (lab (s e)) (lab (t e))) A} := by
        rw [filter_image, card_image_of_injOn]
        · simp only [tot_insert]
        · intro A hA B hB hAB
          have hn : ∀ C ∈ ({A ∈ powersetCard k l.toFinset | Tot s t lab (insert e A)} : Finset (Finset E)),
              e ∉ C := fun C hC h => he (by
            simpa using (mem_powersetCard.1 (mem_filter.1 hC).1).1 h)
          rw [← erase_insert (hn A hA), ← erase_insert (hn B hB)]
          exact congrArg (fun C => C.erase e) hAB
      rw [h1]
      split_ifs with h
      · have : relab lab (lab (s e)) (lab (t e)) = lab := by
          funext v; unfold relab; split_ifs with hv
          · rw [hv, h]
          · rfl
        rw [this, ih hl]
      · rw [← ih hl, card_relab lab _ _ h, List.map_map]
        rfl
    · rw [disjoint_left]
      intro A hA hB
      obtain ⟨B, -, rfl⟩ := mem_image.1 (mem_filter.1 hB).1
      exact he (by simpa using (mem_powersetCard.1 (mem_filter.1 hA).1).1 (mem_insert_self e B))

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem tot_iff_conn {ends : E → Sym2 V} {s t : E → V} (hst : ∀ e, ends e = s(s e, t e)) {lab : V → ℕ}
    (hlab : Function.Injective lab) (A : Finset E) : Tot s t lab A ↔ ∀ u v, conn ends A u v := by
  constructor
  · intro H u v
    have h := H (fun x => conn ends A u x) (fun x y hxy => by rw [hlab hxy]) (fun e he => by
      have h1 := conn_edge hst he
      exact propext ⟨fun h => (conn ends A).trans h h1, fun h => (conn ends A).trans h ((conn ends A).symm h1)⟩)
      u v
    exact h.mp ((conn ends A).refl u)
  · intro H h _ h2 x y
    exact const_of_conn hst h2 (H x y)

/-- For a connected graph with edges `Fin m` and vertices `Fin n`, the number `N[0,m']` with weights 1 is
computed by `countConn`. -/
theorem N_eq_countConn {n m : ℕ} [NeZero n] (s t : Fin m → Fin n)
    (hc : ∀ u v, conn (fun e => s(s e, t e)) univ u v) (q : ℕ) :
    N (fun e => s(s e, t e)) (fun _ => (1 : ℤ)) 0 q =
      countConn ((List.finRange m).map fun e => ((s e : ℕ), (t e : ℕ))) n (n + q - 1) := by
  classical
  have h := countConn_eq s t (List.finRange m) (List.nodup_finRange m) (fun v => (v : ℕ)) (n + q - 1)
  rw [card_image_of_injective _ Fin.val_injective, card_univ, Fintype.card_fin] at h
  rw [h, N, card_eq_sum_ones, Nat.cast_sum]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine sum_congr ?_ fun A _ => by simp
  ext A
  rw [mem_filter, mem_filter, mem_powersetCard, tot_iff_conn (ends := fun e => s(s e, t e)) (fun _ => rfl)
    Fin.val_injective, comps_of_conn hc, Fintype.card_fin, add_zero]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨fun x _ => by simp, by omega⟩, conn_of_comps h1⟩
  · rintro ⟨⟨-, h1⟩, h2⟩
    have := comps_of_conn h2
    exact ⟨mem_univ _, this, by omega⟩

/-- A test for connectedness: every vertex except 0 has an edge to a smaller vertex. -/
theorem conn_of_smaller {n m : ℕ} [NeZero n] {s t : Fin m → Fin n}
    (h : ∀ v : Fin n, v ≠ 0 → ∃ e, (s e = v ∧ t e < v) ∨ (t e = v ∧ s e < v)) (u v : Fin n) :
    conn (fun e => s(s e, t e)) univ u v := by
  have h0 : ∀ k : ℕ, ∀ v : Fin n, v.1 = k → conn (fun e => s(s e, t e)) univ v 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases hv0 : v = 0
      · subst hv0; exact (conn _ _).refl _
      obtain ⟨e, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ := h v hv0
      · exact (conn _ _).trans (Relation.EqvGen.rel _ _ ⟨e, mem_univ _, rfl⟩) (ih _ (hv ▸ h2) _ rfl)
      · exact (conn _ _).trans (Relation.EqvGen.rel _ _ ⟨e, mem_univ _, Sym2.eq_swap⟩) (ih _ (hv ▸ h2) _ rfl)
  exact (conn _ _).trans (h0 _ u rfl) ((conn _ _).symm (h0 _ v rfl))

end Correct

/-! ## The complete graph with 5 vertices -/

/-- The first ends of the ten edges. -/
def k5s : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]

/-- The second ends of the ten edges. -/
def k5t : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

/-- The table lists every edge of the complete graph once. -/
theorem k5_bijective : Function.Bijective
    (fun e : Fin 10 => (⟨s(k5s e, k5t e), by revert e; decide⟩ : KEdge (Fin 5))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    have h1 := congrArg Subtype.val h
    simp only at h1
    revert a b
    decide
  · rw [Fintype.card_fin, ← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide

/-- **The complete graph with 5 vertices has 222 connected spanning subgraphs with exactly one cycle.** -/
theorem N_K5 : N (Kends (Fin 5)) (fun _ => (1 : ℤ)) 0 1 = 222 := by
  rw [← N_comp_equiv (Kends (Fin 5)) (fun _ => (1 : ℤ)) (Equiv.ofBijective _ k5_bijective)]
  have h := N_eq_countConn k5s k5t (conn_of_smaller (by decide)) 1
  have h1 : countConn ((List.finRange 10).map fun e => ((k5s e : ℕ), (k5t e : ℕ))) 5 (5 + 1 - 1) = 222 := by
    decide +kernel
  rw [h1] at h
  exact h

/-- The sandpile group of the complete graph with 5 vertices is `(ℤ/5)³`. -/
theorem sandpile_K5 :
    Nonempty (Sandpile (Kends (Fin 5)) (fun _ => (1 : ℤ)) {0} ≃+ (Fin 3 → ZMod 5)) :=
  sandpile_complete (Fin 5) 0 (r := 3) (by simp)

/-- For the complete graph with 5 vertices the Fitting ideal of index 2 is `5ℤ`, and it does not contain
`N[0,1] = 222`. -/
theorem K5_fails :
    TauCeti.fittingIdeal ℤ (Sandpile (Kends (Fin 5)) (fun _ => (1 : ℤ)) {0}) 2 = Ideal.span {5} ∧
      N (Kends (Fin 5)) (fun _ => (1 : ℤ)) 0 1 ∉
        TauCeti.fittingIdeal ℤ (Sandpile (Kends (Fin 5)) (fun _ => (1 : ℤ)) {0}) 2 := by
  obtain ⟨e⟩ := sandpile_K5
  have h : TauCeti.fittingIdeal ℤ (Sandpile (Kends (Fin 5)) (fun _ => (1 : ℤ)) {0}) 2 = Ideal.span {5} := by
    rw [fittingIdeal_zmod (fun _ : Fin 3 => 5) (fun _ _ _ => dvd_rfl) e]
    simp
  refine ⟨h, ?_⟩
  rw [h, N_K5, Ideal.mem_span_singleton]
  decide

/-! ## The graph `Y` with 7 vertices and 14 edges -/

/-- The first ends of the edges of `Y`. -/
def ys : Fin 14 → Fin 7 := ![0, 0, 0, 6, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]

/-- The second ends of the edges of `Y`. -/
def yt : Fin 14 → Fin 7 := ![3, 4, 6, 5, 3, 3, 4, 4, 5, 3, 3, 4, 4, 5]

/-- The graph `Y`: the complete bipartite graph with parts `{0,1,2}` and `{3,4,5}`, in which four edges are
doubled and the edge between 0 and 5 is replaced by a path through the vertex 6. -/
def Yends (e : Fin 14) : Sym2 (Fin 7) := s(ys e, yt e)

theorem Y_conn (u v : Fin 7) : conn Yends univ u v := by
  have h3 : ∀ a b : Fin 7, (∃ e, Yends e = s(a, b)) → conn Yends univ a b := fun a b ⟨e, he⟩ =>
    Relation.EqvGen.rel _ _ ⟨e, mem_univ _, he⟩
  have e03 := h3 0 3 (by decide)
  have e04 := h3 0 4 (by decide)
  have e06 := h3 0 6 (by decide)
  have e65 := h3 6 5 (by decide)
  have e13 := h3 1 3 (by decide)
  have e23 := h3 2 3 (by decide)
  have h0 : ∀ v, conn Yends univ 0 v := by
    intro v
    fin_cases v
    · exact (conn _ _).refl _
    · exact (conn _ _).trans e03 ((conn _ _).symm e13)
    · exact (conn _ _).trans e03 ((conn _ _).symm e23)
    · exact e03
    · exact e04
    · exact (conn _ _).trans e06 e65
    · exact e06
  exact (conn _ _).trans ((conn _ _).symm (h0 u)) (h0 v)

/-- **`Y` has 1576 connected spanning subgraphs with exactly one cycle.** -/
theorem N_Y : N Yends (fun _ => (1 : ℤ)) 0 1 = 1576 := by
  have h := N_eq_countConn ys yt Y_conn 1
  have h1 : countConn ((List.finRange 14).map fun e => ((ys e : ℕ), (yt e : ℕ))) 7 (7 + 1 - 1) = 1576 := by
    decide +kernel
  rw [h1] at h
  exact h

/-- The names of the vertices of `Y` other than 0. -/
def yv (i : Fin 6) : {v : Fin 7 // v ∉ ({0} : Finset (Fin 7))} := ⟨i.succ, by simp⟩

theorem yv_bijective : Function.Bijective yv :=
  ⟨fun a b h => Fin.succ_injective _ (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (by simpa using hv : v ≠ 0)
    exact ⟨i, rfl⟩⟩

/-- The Laplacian of `Y` without row and column 0. -/
def yL : Matrix (Fin 6) (Fin 6) ℤ :=
  !![5, 0, -2, -2, -1, 0; 0, 5, -2, -2, -1, 0; -2, -2, 5, 0, 0, 0; -2, -2, 0, 5, 0, 0;
    -1, -1, 0, 0, 3, -1; 0, 0, 0, 0, -1, 2]

/-- An invertible matrix with `yP * yL * yQ` diagonal. -/
def yP : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0; -3, 0, 0, 0, -1, 0; -6, 0, 1, 0, -2, 0; -30, 0, 4, 1, -10, 0;
    -74, -1, 10, 0, -25, 0; -145, 0, 22, 2, -48, 1]

/-- The inverse of `yP`. -/
def yP' : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0; -1, 5, 10, 0, -1, 0; 0, -2, 1, 0, 0, 0; 0, -2, -4, 1, 0, 0;
    3, -1, 0, 0, 0, 0; -1, 0, -14, -2, 0, 1]

/-- An invertible matrix with `yP * yL * yQ` diagonal. -/
def yQ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, -2, 5; 0, 1, 2, 0, -3, 5; 0, 0, 1, 0, -2, 4; 0, 0, 0, 1, -2, 4;
    1, 0, -2, -2, -2, 9; 0, 0, -8, -6, -1, 17]

theorem yL_eq (i j : Fin 6) : redLap Yends (fun _ => (1 : ℤ)) {0} (yv i) (yv j) = yL i j := by
  have key : (Matrix.of fun i j : Fin 6 => ∑ e : Fin 14, d ℤ ys yt e i.succ * d ℤ ys yt e j.succ) = yL := by
    decide +kernel
  rw [redLap, Matrix.submatrix_apply, lap_apply (ends := Yends) (s := ys) (t := yt) (fun _ => rfl), ← key]
  simp only [one_mul]
  rfl

/-- **The sandpile group of `Y`** is `ℤ/5 ⊕ ℤ/5 ⊕ ℤ/25`. The value of `![5, 5, 25] i` is the order of the
summand with number `i`. -/
theorem sandpile_Y :
    Nonempty (Sandpile Yends (fun _ => (1 : ℤ)) {0} ≃+ ((i : Fin 3) → ZMod (![5, 5, 25] i))) := by
  let I := {v : Fin 7 // v ∉ ({0} : Finset (Fin 7))}
  let ι : Fin 6 ≃ I := Equiv.ofBijective yv yv_bijective
  let sh : Fin 3 → Fin 6 := ![3, 4, 5]
  let h : Fin 6 → ℤ := ![1, 1, 1, 5, 5, 25]
  let φ : (I → ℤ) →ₗ[ℤ] ((i : Fin 3) → ZMod (![5, 5, 25] i)) :=
    LinearMap.pi fun j => (Int.castAddHom (ZMod (![5, 5, 25] j))).toIntLinearMap.comp
      ((LinearMap.proj (sh j)).comp (yP.mulVecLin.comp (LinearMap.funLeft ℤ ℤ ι)))
  have hφ : ∀ x j, φ x j = ((yP.mulVec (x ∘ ι) (sh j) : ℤ) : ZMod (![5, 5, 25] j)) := fun _ _ => rfl
  have hPP' : yP * yP' = 1 := by decide +kernel
  have hP'P : yP' * yP = 1 := by decide +kernel
  have hLQ : yL * yQ = yP' * Matrix.diagonal h := by decide +kernel
  have hPL : yP * yL = Matrix.diagonal h * !![-5, 0, 2, 2, 1, 0; -14, 1, 6, 6, 0, 1;
      -30, 0, 17, 12, 0, 2; -30, 0, 16, 13, 0, 2; -73, 0, 40, 30, 0, 5; -29, 0, 16, 12, 0, 2] := by
    decide +kernel
  have hsh : ∀ j, h (sh j) = ((![5, 5, 25] j : ℕ) : ℤ) := by decide
  have hh : ∀ i, h i = 1 ∨ ∃ j, i = sh j := by decide
  have hL : ∀ y : I → ℤ, (redLap Yends (fun _ => (1 : ℤ)) {0}).mulVecLin y ∘ ι = yL.mulVec (y ∘ ι) := by
    intro y
    ext i
    rw [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp ι]
    exact sum_congr rfl fun j _ => congrArg (· * y (ι j)) (yL_eq i j)
  have hs : Function.Surjective φ := by
    intro y
    choose c hc using fun j => ZMod.intCast_surjective (y j)
    refine ⟨(yP'.mulVec ![0, 0, 0, c 0, c 1, c 2]) ∘ ι.symm, ?_⟩
    ext j
    have h1 : ((yP'.mulVec ![0, 0, 0, c 0, c 1, c 2]) ∘ ι.symm) ∘ ι = yP'.mulVec ![0, 0, 0, c 0, c 1, c 2] := by
      ext; simp
    rw [hφ, h1, Matrix.mulVec_mulVec, hPP', Matrix.one_mulVec, ← hc j]
    congr 1
    fin_cases j <;> rfl
  have hk : LinearMap.range (redLap Yends (fun _ => (1 : ℤ)) {0}).mulVecLin = LinearMap.ker φ := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      ext j
      rw [hφ, hL, Matrix.mulVec_mulVec, hPL, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hsh,
        Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_right _ _
    · intro hx
      have h1 : ∀ i, h i ∣ yP.mulVec (x ∘ ι) i := by
        intro i
        rcases hh i with h1 | ⟨j, rfl⟩
        · rw [h1]; exact one_dvd _
        · have := congrFun hx j
          rwa [hφ, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hsh] at this
      choose b hb using h1
      have hb' : yP.mulVec (x ∘ ι) = (Matrix.diagonal h).mulVec b := by
        ext i; rw [hb, Matrix.mulVec_diagonal]
      have h2 : x ∘ ι = yL.mulVec (yQ.mulVec b) := by
        rw [Matrix.mulVec_mulVec, hLQ, ← Matrix.mulVec_mulVec, ← hb', Matrix.mulVec_mulVec, hP'P,
          Matrix.one_mulVec]
      refine ⟨yQ.mulVec b ∘ ι.symm, ?_⟩
      apply ι.surjective.injective_comp_right
      change _ ∘ ι = x ∘ ι
      rw [hL, h2]
      congr 1; ext; simp
  exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hs)).toAddEquiv⟩

/-- For the graph `Y` the Fitting ideal of index 2 is `5ℤ`, and it does not contain `N[0,1] = 1576`. -/
theorem Y_fails :
    TauCeti.fittingIdeal ℤ (Sandpile Yends (fun _ => (1 : ℤ)) {0}) 2 = Ideal.span {5} ∧
      N Yends (fun _ => (1 : ℤ)) 0 1 ∉
        TauCeti.fittingIdeal ℤ (Sandpile Yends (fun _ => (1 : ℤ)) {0}) 2 := by
  obtain ⟨e⟩ := sandpile_Y
  have h : TauCeti.fittingIdeal ℤ (Sandpile Yends (fun _ => (1 : ℤ)) {0}) 2 = Ideal.span {5} := by
    rw [fittingIdeal_zmod ![5, 5, 25] (by decide) e]
    rfl
  refine ⟨h, ?_⟩
  rw [h, N_Y, Ideal.mem_span_singleton]
  decide

end TutteSandpile
