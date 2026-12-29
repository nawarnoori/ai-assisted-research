import Weighted.Count

/-!
# The weighted state sum of the graph of a closed braid

Lemma 9.2 and Proposition 7.1 of paper I for the graphs of closed braids: the power series
`F(G, w) = ∑ w^A t^(-c(A)) x^(c(A) + m(A))` equals the trace of a word up to a unit, and its coefficient
of `x ^ j` lies in the Fitting ideal `Fitt_{2j}` of the cokernel of the reduced Laplacian.
-/

open Finset JonesFitting TauCeti TutteSandpile

namespace Weighted

variable {k n : ℕ}

/-! ### The number of vertices, and connectedness -/

/-- A graph has at most as many vertices as edges and components together. -/
theorem card_le_card_add_comps {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {s t : E → V} (hst : ∀ e, ends e = s(s e, t e)) (B : Finset E) :
    Fintype.card V ≤ B.card + comps ends B := by
  let L : (V → ℚ) →ₗ[ℚ] (B → ℚ) :=
    { toFun := fun h e => h (s e.1) - h (t e.1)
      map_add' := fun a b => by ext e; simp only [Pi.add_apply]; ring
      map_smul' := fun a b => by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := Submodule.finrank_le (LinearMap.range L)
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  rw [Fintype.card_coe] at h2
  have hv : ∀ h : V → ℚ, h ∈ LinearMap.ker L ↔ ∀ e ∈ B, h (s e) = h (t e) := by
    intro h
    rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
    exact forall₂_congr fun e he => sub_eq_zero
  let φ : (Quotient (conn ends B) → ℚ) ≃ₗ[ℚ] LinearMap.ker L :=
    { toFun := fun h => ⟨fun v => h ⟦v⟧, (hv _).2 fun e he => congrArg h (Quotient.sound (conn_edge hst he))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun h => Quotient.lift h.1 fun a b hab => const_of_conn hst ((hv _).1 h.2) hab
      left_inv := fun h => by ext q; induction q using Quotient.ind; rfl
      right_inv := fun h => rfl }
  have : Fintype (Quotient (conn ends B)) := Fintype.ofFinite _
  have h3 : Module.finrank ℚ (LinearMap.ker L) = comps ends B := by
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, comps, Nat.card_eq_fintype_card]
  omega

theorem vtx_seg (i : Fin k → Fin n) (c : Bool) (j : ℕ) (hj : j < n + 2) (hc : j.bodd = c) (l : ℕ) :
    ∀ l' (h : l ≤ l') (hl : l' < k + 1), (∀ m : Fin k, l ≤ m → (m : ℕ) < l' → (i m : ℕ) + 1 ≠ j) →
      vtx i c j l hj (by omega) hc = vtx i c j l' hj hl hc := by
  intro l' h
  induction l', h using Nat.le_induction with
  | base => intro _ _; rfl
  | succ l' h ih =>
    intro hl H
    rw [ih (by omega) fun m h1 h2 => H m h1 (by omega)]
    exact vtx_strip i c ⟨l', by omega⟩ j hj (H ⟨l', by omega⟩ h (by simp)).symm hc

/-- The number of crossings in shaded gaps. -/
def crossingsS (i : Fin k → Fin n) (c : Bool) : ℕ :=
  (univ.filter fun m => (i m + 1 : ℕ).bodd = c).card

/-- The outer gaps that are shaded. -/
def outer (n : ℕ) (c : Bool) : ℕ :=
  (univ.filter fun j : Fin (n + 2) => (j : ℕ).bodd = c ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = n + 1)).card

/-- The crossings in the gap `j` from the level `l` downwards. -/
def below (i : Fin k → Fin n) (j l : ℕ) : Finset (Fin k) := univ.filter fun m => (i m : ℕ) + 1 = j ∧ l ≤ m

/-- Every shaded face lies directly above one crossing of its gap, or it is a whole outer gap. -/
theorem card_vert (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool) :
    Fintype.card (Vert i c) = crossingsS i c + outer n c := by
  classical
  let Φ : {m : Fin k // (i m + 1 : ℕ).bodd = c} ⊕
      {j : Fin (n + 2) // (j : ℕ).bodd = c ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = n + 1)} → Vert i c :=
    Sum.elim (fun m => vtx i c (i m.1 + 1) m.1 (by omega) (by omega) m.2)
      (fun j => vtx i c j.1 0 j.1.2 (by omega) j.2.1)
  have hΦ : Function.Bijective Φ := by
    constructor
    · let q : ℕ → ℕ → ℕ × WithTop (Fin k) := fun j l =>
        (j, if (below i j l).Nonempty then (below i j l).min else (below i j 0).min)
      have hq : IsFace i q := by
        refine ⟨fun m j _ hne => ?_, fun j _ => ?_⟩
        · have : below i j m = below i j (m + 1) := by
            ext m'
            simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
            refine and_congr_right fun h => ⟨fun h1 => ?_, fun h1 => by omega⟩
            rcases Nat.lt_or_ge (m : ℕ) m' with h2 | h2
            · exact h2
            · have : m' = m := Fin.ext (by omega)
              exact absurd (this ▸ h).symm hne
          simp only [q, this]
        · have : below i j k = ∅ := by
            ext m'
            simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            omega
          simp [q, this]
      obtain ⟨f, hf⟩ := hq.exists_fun c
      have hm : ∀ m : Fin k, q (i m + 1) m = ((i m : ℕ) + 1, (m : WithTop (Fin k))) := by
        intro m
        have hmem : m ∈ below i (i m + 1) m := by simp [below]
        simp only [q]
        rw [ite_eq_left ⟨m, hmem⟩]
        congr 1
        refine le_antisymm (Finset.min_le hmem) (Finset.le_min fun a ha => ?_)
        simp only [below, Finset.mem_filter] at ha
        exact WithTop.coe_le_coe.2 (Fin.le_def.2 ha.2.2)
      rintro (⟨m, h⟩ | ⟨j, h⟩) (⟨m', h'⟩ | ⟨j', h'⟩) he
      · have h1 := congrArg f he
        simp only [Φ, Sum.elim_inl, hf, hm] at h1
        have h2 := (Prod.ext_iff.1 h1).2
        have h3 : m = m' := WithTop.coe_injective h2
        subst h3; rfl
      · have h1 : (i m + 1 : ℕ) = j' := congrArg (fun v : Vert i c => (gapOf v.1 : ℕ)) he
        omega
      · have h1 : (j : ℕ) = i m' + 1 := congrArg (fun v : Vert i c => (gapOf v.1 : ℕ)) he
        omega
      · have h1 := congrArg (fun v => gapOf v.1) he
        have h2 : j = j' := h1
        subst h2; rfl
    · intro v
      obtain ⟨j, l, hj, hl, hc, rfl⟩ := vtx_surj v
      -- the first crossing of the gap from a level downwards
      have hfirst : ∀ l (hl : l < k + 1), (below i j l).Nonempty → ∃ a, Φ a = vtx i c j l hj hl hc := by
        intro l hl hne
        set m := (below i j l).min' hne with hmdef
        have hm := Finset.min'_mem _ hne
        rw [← hmdef] at hm
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hc' : (i m + 1 : ℕ).bodd = c := by rw [hm.1]; exact hc
        refine ⟨Sum.inl ⟨m, hc'⟩, ?_⟩
        have h1 := vtx_seg i c j hj hc l m hm.2 (by omega) fun m' h1 h2 h3 => by
          have := Finset.min'_le (below i j l) m' (by simp [below, h1, h3])
          rw [← hmdef] at this
          exact absurd (Fin.le_def.1 this) (by omega)
        rw [h1]
        have h2 : ∀ j' (hj' : j' < n + 2) (hc' : j'.bodd = c), j' = j →
            vtx i c j' m hj' (by omega) hc' = vtx i c j m hj (by omega) hc := by
          rintro _ _ _ rfl; rfl
        exact h2 _ _ _ hm.1
      by_cases hne : (below i j l).Nonempty
      · exact hfirst l hl hne
      · have h1 : vtx i c j l hj hl hc = vtx i c j 0 hj (by omega) hc := by
          rw [vtx_close i c j hj hc]
          refine vtx_seg i c j hj hc l k (by omega) (by omega) fun m h1 _ h3 => hne ⟨m, ?_⟩
          simp [below, h1, h3]
        rw [h1]
        by_cases ho : j = 0 ∨ j = n + 1
        · exact ⟨Sum.inr ⟨⟨j, hj⟩, hc, ho⟩, rfl⟩
        · obtain ⟨m, hm⟩ := hocc ⟨j - 1, by omega⟩
          refine hfirst 0 (by omega) ⟨m, ?_⟩
          simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, hm]
          omega
  rw [← Fintype.card_of_bijective hΦ, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  rfl

theorem outer_add (n : ℕ) (c : Bool) : outer n c + 2 * unshaded n c = n + 3 := by
  have h1 : outer n c = (if (0 : ℕ).bodd = c then 1 else 0) + if (n + 1).bodd = c then 1 else 0 := by
    have : (univ.filter fun j : Fin (n + 2) => (j : ℕ).bodd = c ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = n + 1)) =
        Finset.filter (fun j : Fin (n + 2) => (j : ℕ).bodd = c) {0, Fin.last (n + 1)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero, Fin.val_last]
      tauto
    rw [outer, this, Finset.card_filter, Finset.sum_pair (by simp [Fin.ext_iff])]
    rfl
  have h2 : unshaded n c = ∑ j ∈ range (n + 2), if ¬ j.bodd = c then 1 else 0 := by
    rw [unshaded, Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun j => if ¬ j.bodd = c then 1 else 0)]
  rw [h1, h2]
  clear h1 h2
  induction n with
  | zero => cases c <;> decide
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h3 := @bodd_ne (n + 1) c
    by_cases h : (n + 1).bodd = c
    · have h4 : ¬ (n + 1 + 1).bodd = c := h3.2 h
      rw [ite_eq_left h] at ih
      rw [ite_eq_right h4, ite_eq_left h4]; omega
    · have h4 : (n + 1 + 1).bodd = c := by by_contra h5; exact h (h3.1 h5)
      rw [ite_eq_right h] at ih
      rw [ite_eq_left h4, ite_eq_right (not_not.2 h4)]; omega

/-- The graph of a connected closed braid is connected. -/
theorem comps_univ (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool) :
    comps (edge i c) univ = 1 := by
  let s := conn (edge i c) univ
  let f : Vert i c → Quotient s := Quotient.mk s
  have hf : ∀ m, f (src i c m) = f (tgt i c m) := fun m => Quotient.sound
    (conn_edge (ends := edge i c) (s := src i c) (t := tgt i c) (fun _ => rfl) (mem_univ m))
  -- the class does not depend on the level
  have h0 : ∀ (m : Fin k) j (hj : j < n + 2) (hc : j.bodd = c),
      f (vtx i c j (m + 1) hj (by omega) hc) = f (vtx i c j m hj (by omega) hc) := by
    intro m j hj hc
    by_cases h : j = i m + 1
    · subst h
      have := hf m
      rw [src, tgt, dite_eq_left hc, dite_eq_left hc] at this
      exact this.symm
    · exact congrArg f (vtx_strip i c m j hj h hc).symm
  have h1 : ∀ j (hj : j < n + 2) (hc : j.bodd = c) l (hl : l < k + 1),
      f (vtx i c j l hj hl hc) = f (vtx i c j 0 hj (by omega) hc) := by
    intro j hj hc l
    induction l with
    | zero => intro _; rfl
    | succ l ih =>
      intro hl
      rw [← ih (by omega)]
      exact h0 ⟨l, by omega⟩ j hj hc
  have h2 : ∀ j (hj : j + 2 < n + 2) (hc : j.bodd = c),
      f (vtx i c (j + 2) 0 hj (by omega) (by rw [bodd_two]; exact hc)) =
        f (vtx i c j 0 (by omega) (by omega) hc) := by
    intro j hj hc
    obtain ⟨m, hm⟩ := hocc ⟨j, by omega⟩
    have hmj : (i m : ℕ) = j := by rw [hm]
    subst hmj
    have hc' : ¬ (i m + 1 : ℕ).bodd = c := bodd_ne.2 hc
    have := hf m
    rw [src, tgt, dite_eq_right hc', dite_eq_right hc', h1, h1 (i m)] at this
    exact this
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ∀ j (hj : j < n + 2) (hc : j.bodd = c),
      f (vtx i c j 0 hj (by omega) hc) = f v₀ := by
    have h01 : ∃ j₀, ∃ (hj₀ : j₀ < 2) (hc₀ : j₀.bodd = c), ∀ j < 2, j.bodd = c → j = j₀ := by
      cases c
      · exact ⟨0, by omega, rfl, fun j hj h => by interval_cases j <;> simp_all⟩
      · exact ⟨1, by omega, rfl, fun j hj h => by interval_cases j <;> simp_all⟩
    obtain ⟨j₀, hj₀, hc₀, huniq⟩ := h01
    refine ⟨vtx i c j₀ 0 (by omega) (by omega) hc₀, fun j => ?_⟩
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hc
      rcases Nat.lt_or_ge j 2 with h | h
      · have := huniq j h hc
        subst this; rfl
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' h
        have hc' : j'.bodd = c := by rw [bodd_two] at hc; exact hc
        rw [h2 j' hj hc']
        exact ih j' (by omega) (by omega) hc'
  have h3 : ∀ z : Quotient s, z = f v₀ := by
    intro z
    induction z using Quotient.ind with
    | _ v =>
      obtain ⟨j, l, hj, hl, hc, rfl⟩ := vtx_surj v
      exact (h1 j hj hc l hl).trans (hv₀ j hj hc)
  exact Nat.card_eq_one_iff_exists.2 ⟨f v₀, h3⟩

/-! ### The power series `F(G, w)` -/

section
variable {A : Type*} [CommRing A]

/-- The corank `c(A)` and the nullity `m(A)` of a set of edges. -/
noncomputable def corank {V E : Type*} [Fintype E] (ends : E → Sym2 V) (B : Finset E) : ℕ :=
  comps ends B - comps ends univ
noncomputable def nullity {V E : Type*} [Fintype V] (ends : E → Sym2 V) (B : Finset E) : ℕ :=
  B.card + comps ends B - Fintype.card V

/-- The sum `F(G, w) = ∑ w^A t^(-c(A)) x^(c(A) + m(A))` over all sets `A` of edges, with `x = 1 + t`. -/
noncomputable def Fsum {V E : Type*} [Fintype V] [Fintype E] (t : Aˣ) (ends : E → Sym2 V) (w : E → A) : A :=
  ∑ B : Finset E, (∏ e ∈ B, w e) * ((t⁻¹ ^ corank ends B : Aˣ) : A) *
    (1 + (t : A)) ^ (corank ends B + nullity ends B)

/-- The weights of the letters: `w` in an unshaded gap and `1 / (t w)` in a shaded gap. -/
def letterWeight (i : Fin k → Fin n) (c : Bool) (t : Aˣ) (w : Fin k → Aˣ) (m : Fin k) : A :=
  if (i m + 1 : ℕ).bodd = c then ((t * w m)⁻¹ : Aˣ) else (w m : A)

/-- A choice of turn-backs corresponds to a set of edges. -/
def choiceEquiv (i : Fin k → Fin n) (c : Bool) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun := edgesOf i c
  invFun B m := if (i m + 1 : ℕ).bodd = c then decide (m ∉ B) else decide (m ∈ B)
  left_inv b := by
    funext m
    by_cases h : (i m + 1 : ℕ).bodd = c
    · simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left h]
      cases b m <;> simp
    · simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_right h]
      cases b m <;> simp
  right_inv B := by
    ext m
    by_cases h : (i m + 1 : ℕ).bodd = c
    · simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left h]
      simp
    · simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_right h]
      simp

theorem card_edgesOf (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) :
    (edgesOf i c b).card + turnsS i c b = turnsU i c b + crossingsS i c := by
  simp only [edgesOf, turnsS, turnsU, crossingsS, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (i m + 1 : ℕ).bodd = c <;> simp only [h, ite_true, ite_false] <;> cases b m <;> simp

theorem turns_eq (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) :
    turns b = turnsS i c b + turnsU i c b := by
  simp only [turns, turnsS, turnsU, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (i m + 1 : ℕ).bodd = c <;> simp only [h] <;> cases b m <;> simp

/-- Formula (27) of the paper: the number of closed curves is `c(A) + m(A) + 1`. -/
theorem curves_eq_corank_add_nullity (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool)
    (b : Fin k → Bool) : curves i b =
      corank (edge i c) (edgesOf i c b) + nullity (edge i c) (edgesOf i c b) + 1 ∧
    Fintype.card (Vert i c) ≤ (edgesOf i c b).card + comps (edge i c) (edgesOf i c b) := by
  have h1 := curves_eq i c b
  have h2 := card_edgesOf i c b
  have h3 := card_vert i hocc c
  have h4 := outer_add n c
  have h5 : 0 < comps (edge i c) (edgesOf i c b) := by
    have : Nonempty (Vert i c) := by
      cases c
      · exact ⟨vtx i _ 0 0 (by omega) (by omega) rfl⟩
      · exact ⟨vtx i _ 1 0 (by omega) (by omega) rfl⟩
    have : Nonempty (Quotient (conn (edge i c) (edgesOf i c b))) := this.map (Quotient.mk _)
    exact Nat.card_pos
  have h7 : Fintype.card (Vert i c) ≤ (edgesOf i c b).card + comps (edge i c) (edgesOf i c b) :=
    card_le_card_add_comps (s := src i c) (t := tgt i c) (fun _ => rfl) _
  refine ⟨?_, h7⟩
  rw [corank, nullity, comps_univ i hocc c]
  omega

/-- **Lemma 9.2 of the paper**: the state sum of the word, times the weights in the shaded gaps, is
`F(G, w)` times a power of `t`. The exponent `n + 1 - u`, with `u` the number of unshaded gaps, is the
number of shaded gaps minus one. -/
theorem stateSum_eq_Fsum (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool) (t : Aˣ)
    (w : Fin k → Aˣ) :
    stateSum t i (letterWeight i c t w) * ∏ m with (i m + 1 : ℕ).bodd = c, (w m : A) =
      ((t ^ ((n + 1 : ℤ) - unshaded n c) : Aˣ) : A) * Fsum t (edge i c) fun m => (w m : A) := by
  rw [stateSum, Fsum, Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (choiceEquiv i c) _ _ fun b => ?_
  rw [show choiceEquiv i c b = edgesOf i c b from rfl]
  obtain ⟨h1, h7⟩ := curves_eq_corank_add_nullity i hocc c b
  have h2 := curves_eq i c b
  have h3 : corank (edge i c) (edgesOf i c b) = comps (edge i c) (edgesOf i c b) - 1 := by
    rw [corank, comps_univ i hocc c]
  have h5 : 0 < comps (edge i c) (edgesOf i c b) := by
    have : Nonempty (Vert i c) := by
      cases c
      · exact ⟨vtx i _ 0 0 (by omega) (by omega) rfl⟩
      · exact ⟨vtx i _ 1 0 (by omega) (by omega) rfl⟩
    have : Nonempty (Quotient (conn (edge i c) (edgesOf i c b))) := this.map (Quotient.mk _)
    exact Nat.card_pos
  have hprod : (∏ m, if b m then letterWeight i c t w m else 1) *
      ∏ m with (i m + 1 : ℕ).bodd = c, (w m : A) =
      (∏ m ∈ edgesOf i c b, (w m : A)) * ((t⁻¹ ^ turnsS i c b : Aˣ) : A) := by
    rw [Units.val_pow_eq_pow_val, turnsS, ← Finset.prod_const, edgesOf, Finset.prod_filter,
      Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    by_cases h : (i m + 1 : ℕ).bodd = c
    · cases hb : b m
      · simp only [h, ite_true]; simp
      · simp only [letterWeight, h, ite_true, mul_inv, Units.val_mul]
        simp
    · cases hb : b m <;> simp only [letterWeight, h, ite_false] <;> simp
  have hexp : t⁻¹ ^ turnsS i c b * t ^ (((n + 1 : ℕ) + turns b - curves i b : ℤ) / 2) =
      t ^ ((n + 1 : ℤ) - unshaded n c) * t⁻¹ ^ corank (edge i c) (edgesOf i c b) := by
    rw [inv_pow, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_neg,
      ← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add]
    congr 1
    have h4 := turns_eq i c b
    omega
  have hexp' := congrArg (Units.val) hexp
  rw [Units.val_mul, Units.val_mul] at hexp'
  rw [h1, Nat.add_sub_cancel]
  rw [h1] at hexp'
  linear_combination ((((t ^ (((n + 1 : ℕ) + turns b -
      ((corank (edge i c) (edgesOf i c b) + nullity (edge i c) (edgesOf i c b) + 1 : ℕ) : ℤ)) / 2) :
      Aˣ) : A)) * (1 + (t : A)) ^ (corank (edge i c) (edgesOf i c b) +
        nullity (edge i c) (edgesOf i c b))) * hprod +
    ((∏ m ∈ edgesOf i c b, (w m : A)) * (1 + (t : A)) ^ (corank (edge i c) (edgesOf i c b) +
        nullity (edge i c) (edgesOf i c b))) * hexp'
end

/-- The numbers `corank` and `nullity` are the numbers `c` and `m` in the definition of `N[c, m]`; no
subtraction in their definitions is cut off at zero. -/
theorem corank_nullity_spec (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool) (B : Finset (Fin k)) :
    comps (edge i c) B = comps (edge i c) univ + corank (edge i c) B ∧
      B.card + comps (edge i c) B = Fintype.card (Vert i c) + nullity (edge i c) B := by
  have h1 : 0 < comps (edge i c) B := by
    have : Nonempty (Vert i c) := by
      cases c
      · exact ⟨vtx i _ 0 0 (by omega) (by omega) rfl⟩
      · exact ⟨vtx i _ 1 0 (by omega) (by omega) rfl⟩
    have : Nonempty (Quotient (conn (edge i c) B)) := this.map (Quotient.mk _)
    exact Nat.card_pos
  have h2 := card_le_card_add_comps (ends := edge i c) (s := src i c) (t := tgt i c) (fun _ => rfl) B
  rw [corank, nullity, comps_univ i hocc c]
  omega

/-- The exponent of `t` in the form of the paper: twice the exponent is `n + r - S` with `n + 1` strands,
`r + 1` vertices and `S` crossings in shaded gaps. -/
theorem exponent_eq (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool) :
    2 * ((n + 1 : ℤ) - unshaded n c) = n + (Fintype.card (Vert i c) - 1) - crossingsS i c := by
  have h1 := card_vert i hocc c
  have h2 := outer_add n c
  omega

/-! ### The theorem -/

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The constant terms of the weights, which are units of `R`. -/
noncomputable def w₀ (w : Fin k → R⟦X⟧ˣ) (m : Fin k) : Rˣ := Units.map (constantCoeff (R := R)) (w m)

/-- **Proposition 7.1 of the paper, for the graph of a closed braid.** Let `R` be a commutative ring and
let the weights be units of `R⟦x⟧`. The coefficient of `x ^ j` in `F(G, w)` lies in the Fitting ideal
`Fitt_{2j}` of the cokernel of the reduced Laplacian for the constant terms of the weights. -/
theorem coeff_Fsum_mem_fittingIdeal (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool)
    (w : Fin k → R⟦X⟧ˣ) (r : Vert i c) (j : ℕ) :
    coeff j (Fsum (tS R) (edge i c) fun m => (w m : R⟦X⟧)) ∈
      fittingIdeal R (Sandpile (edge i c) (fun m => (w₀ w m : R)) {r}) (2 * j) := by
  rw [fitting_sandpile_eq i hocc c (w₀ w) r]
  have h1 : redM i (gam i c (w₀ w)) = wordM (word i (letterWeight i c (tS R) w)) := by
    rw [wordM_word]
    congr 1
    funext m
    rw [gam, letterWeight]
    split_ifs
    · have h2 : (constantCoeff (R := R)) (((tS R * w m)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
          ((Units.map (constantCoeff (R := R)).toMonoidHom (tS R * w m))⁻¹ : Rˣ) := by
        rw [← map_inv]; rfl
      have h3 : Units.map (constantCoeff (R := R)).toMonoidHom (tS R * w m) = -w₀ w m := by
        ext
        change constantCoeff (((tS R : R⟦X⟧ˣ) : R⟦X⟧) * (w m : R⟦X⟧)) = -constantCoeff (w m : R⟦X⟧)
        rw [tS_val]; simp
      rw [h2, h3, inv_neg, Units.val_neg]
    · rfl
  rw [h1]
  have h4 : stateSum (tS R) i (letterWeight i c (tS R) w) ∈
      coeffIdeal _ (monotone_minors (wordM (word i (letterWeight i c (tS R) w)))) := by
    rw [stateSum_eq_tr, tS_val]
    exact target_le _ (tr_mem_target (wordOp_mem_terms _))
  have h5 := stateSum_eq_Fsum i hocc c (tS R) w
  have h6 : Fsum (tS R) (edge i c) (fun m => (w m : R⟦X⟧)) =
      (((tS R ^ ((n + 1 : ℤ) - unshaded n c))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
        ((∏ m with (i m + 1 : ℕ).bodd = c, (w m : R⟦X⟧)) *
          stateSum (tS R) i (letterWeight i c (tS R) w)) := by
    rw [mul_comm (∏ m with (i m + 1 : ℕ).bodd = c, (w m : R⟦X⟧)), h5, Units.inv_mul_cancel_left]
  have h7 : Fsum (tS R) (edge i c) (fun m => (w m : R⟦X⟧)) ∈
      coeffIdeal _ (monotone_minors (wordM (word i (letterWeight i c (tS R) w)))) := by
    rw [h6]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h4)
  exact h7 j

end Weighted
