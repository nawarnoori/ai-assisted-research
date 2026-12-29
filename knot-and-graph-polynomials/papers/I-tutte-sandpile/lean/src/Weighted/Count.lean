import Weighted.Potts
import Weighted.Kernel

/-!
# The number of closed curves and the number of components

For a set `A` of edges of the graph of a closed braid, `ℓ = 2 k(A) + |A| - |V|`, where `ℓ` is the number
of closed curves of the picture that belongs to `A` and `k(A)` the number of components of `(V, A)`.
This is formula (27) of paper I. The paper reads it off from a neighbourhood of a plane graph.
-/

open Finset TauCeti TauCeti.TemperleyLieb TutteSandpile

namespace Weighted

variable {k n : ℕ}

/-- The edge set that belongs to a choice of turn-backs: in an unshaded gap the edges with a turn-back,
in a shaded gap the edges without one. -/
def edgesOf (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) : Finset (Fin k) :=
  univ.filter fun m => if (i m + 1 : ℕ).bodd = c then b m = false else b m = true

/-- The number of unshaded gaps. -/
def unshaded (n : ℕ) (c : Bool) : ℕ := (univ.filter fun j : Fin (n + 2) => ¬ (j : ℕ).bodd = c).card

/-- The number of turn-backs in shaded gaps, and in unshaded gaps. -/
def turnsS (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) : ℕ :=
  (univ.filter fun m => (i m + 1 : ℕ).bodd = c ∧ b m = true).card
def turnsU (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) : ℕ :=
  (univ.filter fun m => ¬ (i m + 1 : ℕ).bodd = c ∧ b m = true).card

/-- A colouring of the gaps at all levels that agrees with the picture. -/
def Good (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) (σ : Fin (k + 1) → Fin (n + 2) → Fin 4) :
    Prop :=
  σ 0 = σ (Fin.last k) ∧ ∀ m : Fin k,
    (∀ l : Fin (n + 2), ((l : ℕ) ≠ i m + 1 ∨ ¬ ((i m + 1 : ℕ).bodd = c ∧ b m = true)) →
      σ m.castSucc l = σ m.succ l) ∧
    (¬ (i m + 1 : ℕ).bodd = c → b m = true →
      σ m.castSucc ⟨i m, by omega⟩ = σ m.castSucc ⟨i m + 2, by omega⟩)

open Classical in
theorem trace_potts (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) :
    pottsTrace c (n + 1) (prodE 2 (pick i b)) =
      (1 / 2 : ℚ) ^ (n + 3) * ((1 / 2) ^ turnsS i c b * 2 ^ turnsU i c b * Nat.card {σ // Good i c b σ}) := by
  have h1 : pottsRep c (n + 1) (prodE 2 (pick i b)) =
      (List.ofFn fun m => if b m then pot c (n + 1) (i m) else 1).prod := by
    rw [prodE, map_list_prod, List.map_map, prod_map_pick]
    simp only [Function.comp_apply, eg, pottsRep_e]
  rw [pottsTrace_apply, h1, trace_prod_ofFn]
  congr 1
  have h3 : ∀ (σ : Fin (k + 1) → Fin (n + 2) → Fin 4) (m : Fin k),
      (if b m then pot c (n + 1) (i m) else 1 :
        Matrix (Fin (n + 2) → Fin 4) (Fin (n + 2) → Fin 4) ℚ) (σ m.castSucc) (σ m.succ) =
      if (∀ l : Fin (n + 2), ((l : ℕ) ≠ i m + 1 ∨ ¬ ((i m + 1 : ℕ).bodd = c ∧ b m = true)) →
          σ m.castSucc l = σ m.succ l) ∧
        (¬ (i m + 1 : ℕ).bodd = c → b m = true →
          σ m.castSucc ⟨i m, by omega⟩ = σ m.castSucc ⟨i m + 2, by omega⟩)
      then (if (i m + 1 : ℕ).bodd = c ∧ b m = true then (1 / 2 : ℚ) else 1) *
        (if ¬ (i m + 1 : ℕ).bodd = c ∧ b m = true then 2 else 1) else 0 := by
    intro σ m
    cases hb : b m
    · simp [Matrix.one_apply, funext_iff]
    · by_cases hc : (i m + 1 : ℕ).bodd = c
      · have hl : ∀ l : Fin (n + 2), l ≠ ⟨i m + 1, by omega⟩ ↔ (l : ℕ) ≠ i m + 1 := fun l => by
          simp [Fin.ext_iff]
        rw [ite_eq_left rfl, pot, ite_eq_left hc]
        simp only [opS, Matrix.of_apply, hl, hc, and_self, not_true_eq_false, or_false, false_implies,
          and_true, ite_true, ite_false, mul_one]
      · rw [ite_eq_left rfl, pot, ite_eq_right hc]
        simp only [opD, Matrix.of_apply, hc, funext_iff, false_and, not_false_eq_true, or_true,
          true_implies, and_self, ite_true, ite_false, one_mul]
  have h2 : ∀ σ : Fin (k + 1) → Fin (n + 2) → Fin 4,
      (if σ 0 = σ (Fin.last k) then ∏ m, (if b m then pot c (n + 1) (i m) else 1 :
        Matrix (Fin (n + 2) → Fin 4) (Fin (n + 2) → Fin 4) ℚ) (σ m.castSucc) (σ m.succ) else 0) =
      (1 / 2) ^ turnsS i c b * 2 ^ turnsU i c b * if Good i c b σ then 1 else 0 := by
    intro σ
    simp only [h3]
    rw [Finset.prod_ite_zero, Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
      Finset.prod_const, Finset.prod_const, ← ite_and]
    by_cases hG : Good i c b σ
    · rw [ite_eq_left hG, ite_eq_left ⟨hG.1, fun m _ => hG.2 m⟩, mul_one]; rfl
    · rw [ite_eq_right hG, ite_eq_right (fun h => hG ⟨h.1, fun m => h.2 m (mem_univ _)⟩), mul_zero]
  refine (Finset.sum_congr rfl fun σ _ => h2 σ).trans ?_
  rw [← Finset.mul_sum, Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card]

/-- The colourings that agree with the picture, counted: a colour for every component of `(V, A)` and
for every unshaded gap. -/
theorem card_good (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) :
    Nat.card {σ // Good i c b σ} =
      4 ^ (comps (edge i c) (edgesOf i c b) + unshaded n c) := by
  classical
  let r : Vert i c → Vert i c → Prop := fun u v => conn (edge i c) (edgesOf i c b) u v
  have h1 := card_respecting r (Fin 4)
  rw [Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin] at h1
  have h2 : Nat.card ({j : Fin (n + 2) // ¬ (j : ℕ).bodd = c} → Fin 4) = 4 ^ unshaded n c := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_subtype, unshaded]
  have h3 : Nat.card (Quot r) = comps (edge i c) (edgesOf i c b) := rfl
  rw [pow_add, ← h2, ← h3, ← h1, ← Nat.card_prod]
  -- a colouring of the gaps at all levels as a function of natural numbers
  have hface : ∀ σ, Good i c b σ → ∀ j (hj : j < n + 2) (hc : ¬ j.bodd = c) (m) (hm : m < k + 1),
      σ ⟨m, hm⟩ ⟨j, hj⟩ = σ 0 ⟨j, hj⟩ := by
    intro σ hσ j hj hc m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      refine ((hσ.2 ⟨m, by omega⟩).1 ⟨j, hj⟩ ?_).symm
      by_cases h : j = i ⟨m, by omega⟩ + 1
      · right; rintro ⟨h', _⟩; exact hc (h ▸ h')
      · left; exact h
  have hex : ∀ σ, Good i c b σ → ∃ f : Vert i c → Fin 4,
      (∀ u v, r u v → f u = f v) ∧ ∀ j m hj hm hc, f (vtx i c j m hj hm hc) = σ ⟨m, hm⟩ ⟨j, hj⟩ := by
    intro σ hσ
    have hq : IsFace i fun j m => if h : m < k + 1 ∧ j < n + 2 then σ ⟨m, h.1⟩ ⟨j, h.2⟩ else 0 := by
      refine ⟨fun m j hj hne => ?_, fun j hj => ?_⟩
      · have a1 : (m : ℕ) < k + 1 := by omega
        have a2 : (m : ℕ) + 1 < k + 1 := by omega
        simp only [a1, a2, hj, and_self, dite_true]
        exact (hσ.2 m).1 ⟨j, hj⟩ (Or.inl hne)
      · have a1 : 0 < k + 1 := by omega
        have a2 : k < k + 1 := by omega
        simp only [a1, a2, hj, and_self, dite_true]
        exact congrFun hσ.1 ⟨j, hj⟩
    obtain ⟨f, hf⟩ := hq.exists_fun c
    have hf' : ∀ j m hj hm hc, f (vtx i c j m hj hm hc) = σ ⟨m, hm⟩ ⟨j, hj⟩ := fun j m hj hm hc => by
      rw [hf, dite_eq_left ⟨hm, hj⟩]
    refine ⟨f, fun u v huv => ?_, hf'⟩
    refine const_of_conn (ends := edge i c) (s := src i c) (t := tgt i c) (fun _ => rfl) ?_ huv
    intro m hm
    rw [edgesOf, Finset.mem_filter] at hm
    have hm2 := hm.2
    by_cases hc : (i m + 1 : ℕ).bodd = c
    · rw [ite_eq_left hc] at hm2
      rw [src, tgt, dite_eq_left hc, dite_eq_left hc, hf', hf']
      exact (hσ.2 m).1 ⟨i m + 1, by omega⟩ (Or.inr (by simp [hm2]))
    · rw [ite_eq_right hc] at hm2
      rw [src, tgt, dite_eq_right hc, dite_eq_right hc, hf', hf']
      exact ((hσ.2 m).2 hc hm2).symm
  let F : {σ // Good i c b σ} → {f : Vert i c → Fin 4 // ∀ u v, r u v → f u = f v} ×
      ({j : Fin (n + 2) // ¬ (j : ℕ).bodd = c} → Fin 4) :=
    fun σ => (⟨(hex σ.1 σ.2).choose, (hex σ.1 σ.2).choose_spec.1⟩, fun j => σ.1 0 j.1)
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · rintro ⟨σ, hσ⟩ ⟨σ', hσ'⟩ h
    refine Subtype.ext (funext fun m => funext fun j => ?_)
    have ha := congrArg (fun z => z.1.1) h
    have hb := congrArg (fun z => z.2) h
    by_cases hc : (j : ℕ).bodd = c
    · have e1 := (hex σ hσ).choose_spec.2 j m j.2 m.2 hc
      have e2 := (hex σ' hσ').choose_spec.2 j m j.2 m.2 hc
      change σ ⟨m, m.2⟩ ⟨j, j.2⟩ = σ' ⟨m, m.2⟩ ⟨j, j.2⟩
      rw [← e1, ← e2]
      exact congrFun ha _
    · have e1 := hface σ hσ j j.2 hc m m.2
      have e2 := hface σ' hσ' j j.2 hc m m.2
      change σ ⟨m, m.2⟩ ⟨j, j.2⟩ = σ' ⟨m, m.2⟩ ⟨j, j.2⟩
      rw [e1, e2]
      exact congrFun hb ⟨j, hc⟩
  · rintro ⟨⟨f, hf⟩, η⟩
    let σ : Fin (k + 1) → Fin (n + 2) → Fin 4 := fun m j =>
      if h : (j : ℕ).bodd = c then f (vtx i c j m j.2 m.2 h) else η ⟨j, h⟩
    have hedge : ∀ m ∈ edgesOf i c b, f (src i c m) = f (tgt i c m) := fun m hm =>
      hf _ _ (conn_edge (ends := edge i c) (s := src i c) (t := tgt i c) (fun _ => rfl) hm)
    have hσ : Good i c b σ := by
      refine ⟨funext fun j => ?_, fun m => ⟨fun l hl => ?_, fun hc hb => ?_⟩⟩
      · by_cases h : (j : ℕ).bodd = c
        · simp only [σ, h, dite_true]
          exact congrArg f (vtx_close i c j j.2 h)
        · simp only [σ, h, dite_false]
      · by_cases h : (l : ℕ).bodd = c
        · simp only [σ, h, dite_true]
          by_cases hl' : (l : ℕ) = i m + 1
          · have hc : (i m + 1 : ℕ).bodd = c := hl' ▸ h
            have hb : b m = false := by
              rcases hl with hl | hl
              · exact absurd hl' hl
              · by_contra hb'; exact hl ⟨hc, by simpa using hb'⟩
            have := hedge m (by rw [edgesOf, Finset.mem_filter, ite_eq_left hc]; exact ⟨mem_univ _, hb⟩)
            rw [src, tgt, dite_eq_left hc, dite_eq_left hc] at this
            have hgen : ∀ (j : ℕ) (hj : j < n + 2) (h : j.bodd = c), j = i m + 1 →
                f (vtx i c j m hj (by omega) h) = f (vtx i c j (m + 1) hj (by omega) h) := by
              rintro _ _ _ rfl; exact this
            exact hgen l l.2 h hl'
          · exact congrArg f (vtx_strip i c m l l.2 hl' h)
        · simp only [σ, h, dite_false]
      · have hc' : (i m : ℕ).bodd = c := bodd_ne.1 hc
        have hc2 : (i m + 2 : ℕ).bodd = c := by rw [bodd_two]; exact hc'
        have := hedge m (by rw [edgesOf, Finset.mem_filter, ite_eq_right hc]; exact ⟨mem_univ _, hb⟩)
        rw [src, tgt, dite_eq_right hc, dite_eq_right hc] at this
        simp only [σ, hc', hc2, dite_true]
        exact this.symm
    refine ⟨⟨σ, hσ⟩, Prod.ext (Subtype.ext (funext fun v => ?_)) (funext fun j => ?_)⟩
    · obtain ⟨j, m, hj, hm, hc, rfl⟩ := vtx_surj v
      refine ((hex σ hσ).choose_spec.2 j m hj hm hc).trans ?_
      simp only [σ, hc, dite_true]
    · simp only [F, σ, j.2, dite_false]

/-- The two counts of the closed curves compared. -/
theorem curves_eq (i : Fin k → Fin n) (c : Bool) (b : Fin k → Bool) :
    curves i b + (n + 3) + turnsS i c b =
      turnsU i c b + 2 * comps (edge i c) (edgesOf i c b) + 2 * unshaded n c := by
  have h1 := trace_eq_pow_curves i b ℚ 2 _ (isMarkovTrace_pottsTrace c)
  rw [trace_potts, card_good] at h1
  have h2 : ∀ m : ℕ, (1 / 2 : ℚ) ^ m * 2 ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  have h3 : (2 : ℚ) ^ (curves i b + (n + 3) + turnsS i c b) =
      2 ^ (turnsU i c b + 2 * comps (edge i c) (edgesOf i c b) + 2 * unshaded n c) := by
    have h4 : (2 : ℚ) ^ (turnsU i c b + 2 * comps (edge i c) (edgesOf i c b) + 2 * unshaded n c) =
        2 ^ turnsU i c b * 4 ^ (comps (edge i c) (edgesOf i c b) + unshaded n c) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
    rw [pow_add, pow_add, ← h1, h4]
    push_cast
    linear_combination (2 ^ turnsU i c b * 4 ^ (comps (edge i c) (edgesOf i c b) + unshaded n c) *
      ((1 / 2) ^ turnsS i c b * 2 ^ turnsS i c b)) * h2 (n + 3) +
      (2 ^ turnsU i c b * 4 ^ (comps (edge i c) (edgesOf i c b) + unshaded n c)) * h2 (turnsS i c b)
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h3)

end Weighted
