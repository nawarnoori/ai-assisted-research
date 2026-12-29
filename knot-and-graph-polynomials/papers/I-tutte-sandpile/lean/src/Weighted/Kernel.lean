import Weighted.Potential
import Weighted.CokerIso

/-!
# The matrix `M` and the reduced Laplacian

Lemma 9.3 of paper I: the cokernel of `M` and the cokernel of the reduced Laplacian of the graph of
the closed braid have the same Fitting ideals.
-/

open Finset JonesFitting TauCeti PowerSeries

namespace Weighted

variable {k n : ℕ} {R : Type*} [CommRing R] {U : Type*} [AddCommGroup U] [Module R U]

/-- The matrix `M` of the paper for given constant terms `γ` of the weights: `1 - B` without its first
row and column, where `B` is the product of the maps `y ↦ y + γ (y_{i+1} - y_i) ω_i`. -/
def redM (i : Fin k → Fin n) (γ : Fin k → R) : Matrix (Fin n) (Fin n) R :=
  (1 - (List.ofFn fun m => bMat (-1) (γ m) (i m).castSucc (i m).succ).prod).submatrix Fin.succ Fin.succ

theorem wordM_word (i : Fin k → Fin n) (g : Fin k → R⟦X⟧) :
    wordM (word i g) = redM i fun m => constantCoeff (g m) := by
  rw [wordM, wordB, word, List.map_ofFn]; rfl

theorem act_bMat (γ : R) {j s : Fin n} (hjs : j ≠ s) (y : Fin n → U) :
    act (bMat (-1) γ j s) y = fun l => y l + if l = j ∨ l = s then γ • (y s - y j) else 0 := by
  have h : ∀ l b, bMat (-1) γ j s l b = (1 : Matrix (Fin n) (Fin n) R) l b +
      (if l = j ∨ l = s then γ else 0) * ((if b = s then 1 else 0) - if b = j then 1 else 0) := by
    intro l b
    simp only [bMat, blk, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : b = j
    · subst h1
      by_cases h2 : l = b
      · simp [h2, hjs]
      · by_cases h3 : l = s <;> simp [h2, h3, hjs, hjs.symm]
    · by_cases h2 : b = s
      · subst h2
        by_cases h3 : l = j
        · subst h3; simp [hjs, h1]
        · by_cases h4 : l = b <;> simp [h3, h4, h1]
      · by_cases h3 : l = b <;> simp [h1, h2, h3]
  funext l
  simp only [act, h, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, sub_smul,
    Finset.sum_sub_distrib]
  simp [Matrix.one_apply, ite_smul]

theorem levels_unique (k : ℕ) : ∀ (N : Fin k → Matrix (Fin n) (Fin n) R) (v : ℕ → Fin n → U),
    (∀ m : Fin k, v m = act (N m) (v (m + 1))) → v 0 = act (List.ofFn N).prod (v k) := by
  induction k with
  | zero => intro N v _; simp [act_one]
  | succ k ih =>
    intro N v hv
    have h1 := ih (fun m => N m.succ) (fun m => v (m + 1)) fun m => by simpa using hv m.succ
    rw [List.ofFn_succ, List.prod_cons, act_mul, ← h1]
    simpa using hv 0

theorem levels_exist (k : ℕ) : ∀ (N : Fin k → Matrix (Fin n) (Fin n) R) (y : Fin n → U),
    ∃ v : ℕ → Fin n → U, v k = y ∧ ∀ m : Fin k, v m = act (N m) (v (m + 1)) := by
  induction k with
  | zero => intro N y; exact ⟨fun _ => y, rfl, fun m => m.elim0⟩
  | succ k ih =>
    intro N y
    obtain ⟨v, hv, h⟩ := ih (fun m => N m.succ) y
    refine ⟨fun m => Nat.casesOn m (act (N 0) (v 0)) v, hv, fun m => ?_⟩
    refine Fin.cases ?_ (fun m => ?_) m
    · rfl
    · exact h m

/-- The alternating sum of the entries. -/
def alt (y : Fin n → U) : U := ∑ l : Fin n, ((-1 : R) ^ (l : ℕ)) • y l

theorem alt_act (γ : R) (i : Fin n) (y : Fin (n + 1) → U) :
    alt (R := R) (act (bMat (-1) γ i.castSucc i.succ) y) = alt (R := R) y := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  rw [act_bMat γ hne, alt, alt]
  simp only [smul_add, Finset.sum_add_distrib, add_eq_left]
  rw [Finset.sum_eq_add_of_mem i.castSucc i.succ (mem_univ _) (mem_univ _) hne]
  · simp [pow_succ]
  · rintro l - ⟨h1, h2⟩; simp [h1, h2]

theorem alt_prod (k : ℕ) : ∀ (i : Fin k → Fin n) (γ : Fin k → R) (y : Fin (n + 1) → U),
    alt (R := R) (act (List.ofFn fun m => bMat (-1) (γ m) (i m).castSucc (i m).succ).prod y) =
      alt (R := R) y := by
  induction k with
  | zero => intro i γ y; simp [act_one]
  | succ k ih =>
    intro i γ y
    rw [List.ofFn_succ, List.prod_cons, act_mul, alt_act]
    exact ih (fun m => i m.succ) (fun m => γ m.succ) y

/-- The kernel of `M` consists of the vectors with first entry `0` that are fixed by `B`. -/
theorem act_redM_iff (i : Fin k → Fin n) (γ : Fin k → R) (y : Fin n → U) :
    act (redM i γ) y = 0 ↔
      act (List.ofFn fun m => bMat (-1) (γ m) (i m).castSucc (i m).succ).prod
        (Fin.cons 0 y : Fin (n + 1) → U) = Fin.cons 0 y := by
  set B := (List.ofFn fun m => bMat (-1) (γ m) (i m).castSucc (i m).succ).prod with hB
  set y' : Fin (n + 1) → U := Fin.cons 0 y with hy'
  have h1 : ∀ s, act (redM i γ) y s = y' s.succ - act B y' s.succ := by
    intro s
    have : act (redM i γ) y s = act (1 - B) y' s.succ := by
      simp only [act, redM, Matrix.submatrix_apply]
      rw [Fin.sum_univ_succ]; simp [hy']
      rfl
    rw [this, act_sub, act_one]; rfl
  constructor
  · intro h
    have h2 : ∀ s : Fin n, act B y' s.succ = y' s.succ := fun s => by
      have := congrFun h s
      rw [h1] at this
      exact (sub_eq_zero.1 this).symm
    have h3 := alt_prod k i γ y'
    rw [← hB, alt, alt, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun l => (-1 : R) ^ (l : ℕ) • y' l)] at h3
    simp only [h2, add_left_inj] at h3
    funext l
    refine Fin.cases ?_ h2 l
    simpa using h3
  · intro h
    funext s
    rw [h1, h, sub_self]; rfl

/-! ### From a vector to a function on the faces -/

/-- The solution of `p_j + p_{j+1} = u_j` with `p_0 = a`. -/
def fill (a : U) (u : ℕ → U) : ℕ → U
  | 0 => a
  | j + 1 => u j - fill a u j

theorem fill_eq (a : U) (u : ℕ → U) (j : ℕ) : fill a u j = (-1 : ℤ) ^ j • a + fill 0 u j := by
  induction j with
  | zero => simp [fill]
  | succ j ih => rw [fill, ih, fill, pow_succ, mul_neg_one, neg_smul]; abel

theorem fill_add (a : U) (u : ℕ → U) (j : ℕ) : fill a u j + fill a u (j + 1) = u j := by
  rw [fill]; abel

theorem fill_change (a D : U) (u u' : ℕ → U) (p : ℕ)
    (h : ∀ l, u l = u' l + if l = p ∨ l = p + 1 then D else 0) (j : ℕ) :
    fill a u j = fill a u' j + if j = p + 1 then D else 0 := by
  induction j with
  | zero => simp [fill]
  | succ j ih =>
    rw [fill, ih, h, fill]
    by_cases h1 : j = p
    · subst h1; simp; abel
    · by_cases h2 : j = p + 1
      · subst h2; simp
      · simp [h1, h2]

/-- A vector `y` with first entry `0` and `B y = y` comes from a function on the faces with the
rule, and the function can be chosen to vanish at one given place. -/
theorem exists_faces (i : Fin k → Fin n) (γ : Fin k → R) (y : Fin (n + 1) → U)
    (hy : act (List.ofFn fun m => bMat (-1) (γ m) (i m).castSucc (i m).succ).prod y = y) (j₀ m₀ : ℕ) :
    ∃ q : ℕ → ℕ → U, IsFace i q ∧ Rule i γ q ∧ (∀ l : Fin (n + 1), q l k + q (l + 1) k = y l) ∧
      q j₀ m₀ = 0 := by
  obtain ⟨v, hvk, hv⟩ := levels_exist k
    (fun m => bMat (-1) (γ m) (i m).castSucc (i m).succ) y
  have hv0 : v 0 = y := by rw [levels_unique k _ v hv, hvk, hy]
  let u : ℕ → ℕ → U := fun m l => if h : l < n + 1 then v m ⟨l, h⟩ else 0
  have hu : ∀ (m : Fin k) l, u m l = u (m + 1) l + if l = i m ∨ l = i m + 1 then
      γ m • (u (m + 1) (i m + 1) - u (m + 1) (i m)) else 0 := by
    intro m l
    have hne : (i m).castSucc ≠ (i m).succ := (Fin.castSucc_lt_succ).ne
    have a1 : (i m : ℕ) + 1 < n + 1 := by omega
    have a2 : (i m : ℕ) < n + 1 := by omega
    by_cases hl : l < n + 1
    · simp only [u, hl, a1, a2, dite_true]
      rw [hv m, act_bMat _ hne]
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      rfl
    · have h1 : ¬ (l = i m ∨ l = i m + 1) := by omega
      simp only [u, hl, dite_false, h1, ite_false, add_zero]
  let a : U := -((-1 : ℤ) ^ j₀ • fill 0 (u m₀) j₀)
  let q : ℕ → ℕ → U := fun j m => fill a (u m) j
  have hstep : ∀ (m : Fin k) j, q j m = q j (m + 1) + if j = i m + 1 then
      γ m • (u (m + 1) (i m + 1) - u (m + 1) (i m)) else 0 := fun m j =>
    fill_change a _ _ _ _ (hu m) j
  refine ⟨q, ⟨fun m j _ hj => ?_, fun j _ => ?_⟩, fun m => ?_, fun l => ?_, ?_⟩
  · rw [hstep, ite_eq_right hj, add_zero]
  · simp only [q, u, hv0, hvk]
  · rw [hstep, ite_eq_left rfl, add_sub_cancel_left]
    congr 1
    rw [← fill_add a (u (m + 1)) (i m + 1), ← fill_add a (u (m + 1)) (i m)]
    simp only [q]; abel
  · change fill a (u k) l + fill a (u k) (l + 1) = y l
    rw [fill_add]
    simp only [u, l.2, dite_true, hvk, Fin.eta]
  · change fill a (u m₀) j₀ = 0
    rw [fill_eq]
    simp only [a, smul_neg, smul_smul, ← mul_pow]
    simp

/-- A function on the faces with the rule gives a vector with `B y = y`. -/
theorem Rule.fixed {i : Fin k → Fin n} {γ : Fin k → R} {q : ℕ → ℕ → U} (hr : Rule i γ q)
    (hq : IsFace i q) {y : Fin (n + 1) → U} (hy : ∀ l : Fin (n + 1), q l k + q (l + 1) k = y l) :
    act (List.ofFn fun m => bMat (-1) (γ m) (i m).castSucc (i m).succ).prod y = y := by
  let v : ℕ → Fin (n + 1) → U := fun m l => q l m + q (l + 1) m
  have hvk : v k = y := funext hy
  have h0 : v 0 = v k := funext fun l => by simp only [v, hq.close l (by omega), hq.close (l + 1) (by omega)]
  rw [← hvk, ← levels_unique k _ v, h0]
  intro m
  have hne : (i m).castSucc ≠ (i m).succ := (Fin.castSucc_lt_succ).ne
  rw [act_bMat _ hne]
  funext l
  have hrm := hr m
  simp only [v, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, add_assoc, Nat.reduceAdd]
  by_cases h1 : (l : ℕ) = i m
  · rw [hq.strip m l (by omega) (by omega), h1]
    simp only [true_or, ite_true]
    rw [sub_eq_iff_eq_add] at hrm
    rw [hrm]; module
  · by_cases h2 : (l : ℕ) = i m + 1
    · rw [hq.strip m (l + 1) (by omega) (by omega), h2]
      simp only [or_true, ite_true, add_assoc, Nat.reduceAdd]
      rw [sub_eq_iff_eq_add] at hrm
      rw [hrm]; module
    · rw [hq.strip m l (by omega) h2, hq.strip m (l + 1) (by omega) (by omega)]
      simp [h1, h2]

/-! ### The correspondence -/

/-- `y` and `φ` come from the same function on the faces. -/
def Corr (i : Fin k → Fin n) (c : Bool) (γ : Fin k → R) (r : Vert i c) (U : Type*) [AddCommGroup U]
    [Module R U] (y : Fin n → U) (φ : {v // v ∉ ({r} : Finset (Vert i c))} → U) : Prop :=
  ∃ q : ℕ → ℕ → U, IsFace i q ∧ Rule i γ q ∧
    (∀ l : Fin (n + 1), q l k + q (l + 1) k = (Fin.cons 0 y : Fin (n + 1) → U) l) ∧
    ∀ j m hj hm hc, ext0 φ (vtx i c j m hj hm hc) = q j m

theorem IsFace.sub {i : Fin k → Fin n} {q q' : ℕ → ℕ → U} (h : IsFace i q) (h' : IsFace i q') :
    IsFace i fun j m => q j m - q' j m :=
  ⟨fun m j hj hne => by simp only [h.strip m j hj hne, h'.strip m j hj hne],
    fun j hj => by simp only [h.close j hj, h'.close j hj]⟩

theorem Rule.sub {i : Fin k → Fin n} {γ : Fin k → R} {q q' : ℕ → ℕ → U} (h : Rule i γ q)
    (h' : Rule i γ q') : Rule i γ fun j m => q j m - q' j m := fun m => by
  have h1 := h m
  have h2 := h' m
  rw [sub_eq_iff_eq_add] at h1 h2
  simp only [h1, h2]; module

theorem corr_unique₁ (i : Fin k → Fin n) (c : Bool) (γ : Fin k → R) (r : Vert i c) (y : Fin n → U)
    (φ φ' : {v // v ∉ ({r} : Finset (Vert i c))} → U) (h : Corr i c γ r U y φ)
    (h' : Corr i c γ r U y φ') : φ = φ' := by
  obtain ⟨q, hq, hr, hy, hφ⟩ := h
  obtain ⟨q', hq', hr', hy', hφ'⟩ := h'
  have hd := hq.sub hq'
  have hdr := hr.sub hr'
  set d : ℕ → ℕ → U := fun j m => q j m - q' j m with hddef
  have h1 : ∀ s m, m + s = k → ∀ j < n + 2, d j m = (-1 : ℤ) ^ j • d 0 k := by
    intro s
    induction s with
    | zero =>
      intro m hm j
      have hm' : m = k := by omega
      subst hm'
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have e1 := hy ⟨j, by omega⟩
        have e2 := hy' ⟨j, by omega⟩
        have e3 : d j m + d (j + 1) m = 0 := by
          have : d j m + d (j + 1) m = (q j m + q (j + 1) m) - (q' j m + q' (j + 1) m) := by
            simp only [hddef]; abel
          rw [this, e1, e2, sub_self]
        rw [pow_succ, mul_neg_one, neg_smul, ← ih (by omega)]
        exact eq_neg_of_add_eq_zero_right e3
    | succ s ih =>
      intro m hm j hj
      have hmk : m < k := by omega
      have ih' := ih (m + 1) (by omega)
      by_cases hne : j = i ⟨m, hmk⟩ + 1
      · have e := hdr ⟨m, hmk⟩
        simp only at e
        rw [ih' (i ⟨m, hmk⟩ + 2) (by omega), ih' (i ⟨m, hmk⟩) (by omega), pow_add] at e
        simp only [even_two.neg_one_pow, mul_one, sub_self, smul_zero] at e
        rw [hne, sub_eq_zero.1 e]
        exact ih' _ (by omega)
      · rw [hd.strip ⟨m, hmk⟩ j hj hne]
        exact ih' j hj
  obtain ⟨j₀, m₀, hj₀, hm₀, hc₀, hr₀⟩ := vtx_surj r
  have h2 : d j₀ m₀ = 0 := by
    have e1 := hφ j₀ m₀ hj₀ hm₀ hc₀
    have e2 := hφ' j₀ m₀ hj₀ hm₀ hc₀
    rw [← hr₀] at e1 e2
    have e3 : ∀ ψ : {v // v ∉ ({r} : Finset (Vert i c))} → U, ext0 ψ r = 0 := fun ψ => by simp [ext0]
    simp only [hddef]
    rw [← e1, ← e2, e3, e3, sub_self]
  have h3 : d 0 k = 0 := by
    have := h1 (k - m₀) m₀ (by omega) j₀ hj₀
    rw [h2] at this
    have h4 := congrArg (fun z => (-1 : ℤ) ^ j₀ • z) this
    simp only [smul_zero, smul_smul, ← mul_pow] at h4
    simpa using h4.symm
  funext v
  obtain ⟨j, m, hj, hm, hc, hv⟩ := vtx_surj v.1
  have e1 := hφ j m hj hm hc
  have e2 := hφ' j m hj hm hc
  rw [← hv, ext0, dite_eq_left v.2] at e1 e2
  have h4 := h1 (k - m) m (by omega) j hj
  rw [h3, smul_zero] at h4
  exact (e1.trans (sub_eq_zero.1 h4)).trans e2.symm

theorem corr_unique₂ (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool) (w : Fin k → Rˣ)
    (r : Vert i c) (y y' : Fin n → U) (φ : {v // v ∉ ({r} : Finset (Vert i c))} → U)
    (h : Corr i c (gam i c w) r U y φ) (h' : Corr i c (gam i c w) r U y' φ) : y = y' := by
  obtain ⟨q, hq, hr, hy, hφ⟩ := h
  obtain ⟨q', hq', hr', hy', hφ'⟩ := h'
  have hd := hq.sub hq'
  have hdr := hr.sub hr'
  set d : ℕ → ℕ → U := fun j m => q j m - q' j m with hddef
  have hsh : ∀ j m, j < n + 2 → m < k + 1 → j.bodd = c → d j m = 0 := fun j m hj hm hc => by
    simp only [hddef]; rw [← hφ j m hj hm hc, ← hφ' j m hj hm hc, sub_self]
  -- in an unshaded gap the difference does not depend on the level
  have hconst : ∀ j < n + 2, ¬ j.bodd = c → ∀ s m, m + s = k → d j m = d j k := by
    intro j hj hc s
    induction s with
    | zero => intro m hm; rw [show m = k by omega]
    | succ s ih =>
      intro m hm
      have hmk : m < k := by omega
      rw [← ih (m + 1) (by omega)]
      by_cases hne : j = i ⟨m, hmk⟩ + 1
      · have e := hdr ⟨m, hmk⟩
        simp only at e
        have hc' : (i ⟨m, hmk⟩ : ℕ).bodd = c := bodd_ne.1 (hne ▸ hc)
        rw [hsh (i ⟨m, hmk⟩ + 2) (m + 1) (by omega) (by omega) (by rw [bodd_two]; exact hc'),
          hsh (i ⟨m, hmk⟩) (m + 1) (by omega) (by omega) hc', sub_self, smul_zero] at e
        rw [hne]; exact sub_eq_zero.1 e
      · exact hd.strip ⟨m, hmk⟩ j hj hne
  have h01 : d 0 k + d 1 k = 0 := by
    have e1 := hy 0
    have e2 := hy' 0
    simp only [Fin.val_zero, Fin.cons_zero, zero_add] at e1 e2
    have : d 0 k + d 1 k = (q 0 k + q 1 k) - (q' 0 k + q' 1 k) := by simp only [hddef]; abel
    rw [this, e1, e2, sub_self]
  have hall : ∀ j, (j < n + 2 → d j k = 0) ∧ (j + 1 < n + 2 → d (j + 1) k = 0) := by
    intro j
    induction j with
    | zero =>
      by_cases hc : (0 : ℕ).bodd = c
      · have e := hsh 0 k (by omega) (by omega) hc
        rw [e, zero_add] at h01
        exact ⟨fun _ => e, fun _ => h01⟩
      · have e := hsh 1 k (by omega) (by omega) (by by_contra h; exact hc (bodd_ne.1 h))
        rw [e, add_zero] at h01
        exact ⟨fun _ => h01, fun _ => e⟩
    | succ j ih =>
      refine ⟨ih.2, fun hj => ?_⟩
      by_cases hc : (j + 1 + 1).bodd = c
      · exact hsh _ k hj (by omega) hc
      · have hc1 : (j + 1).bodd = c := bodd_ne.1 hc
        have hc0 : ¬ j.bodd = c := fun h => (bodd_ne.2 h) hc1
        obtain ⟨m, hm⟩ := hocc ⟨j, by omega⟩
        have hmj : (i m : ℕ) = j := by rw [hm]
        have e := hdr m
        simp only [gam, hmj] at e
        rw [ite_eq_left hc1, hsh (j + 1) m (by omega) (by omega) hc1,
          hsh (j + 1) (m + 1) (by omega) (by omega) hc1, sub_self,
          hconst (j + 2) hj hc (k - (m + 1)) (m + 1) (by omega),
          hconst j (by omega) hc0 (k - (m + 1)) (m + 1) (by omega), ih.1 (by omega), sub_zero] at e
        have e2 := congrArg (fun z => (-(w m : R)) • z) e
        simpa [smul_smul] using e2.symm
  funext l
  have e1 := hy l.succ
  have e2 := hy' l.succ
  simp only [Fin.cons_succ, Fin.val_succ] at e1 e2
  rw [← e1, ← e2, ← sub_eq_zero]
  have : q (l + 1) k + q (l + 1 + 1) k - (q' (l + 1) k + q' (l + 1 + 1) k) =
      d (l + 1) k + d (l + 1 + 1) k := by simp only [hddef]; abel
  rw [this, (hall (l + 1)).1 (by omega), (hall (l + 1)).2 (by omega), add_zero]

open TutteSandpile in
/-- **Lemma 9.3 of the paper, for the modules**: if every strand crosses its neighbour, the cokernel of
the transpose of `M` is isomorphic to the cokernel of the reduced Laplacian. -/
theorem coker_redM_equiv {R : Type*} [CommRing R] (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p)
    (c : Bool) (w : Fin k → Rˣ) (r : Vert i c) :
    Nonempty (Cok (redM i (gam i c w)) ≃ₗ[R] Cok (redLap (edge i c) (fun m => (w m : R)) {r})) := by
  refine coker_iso _ _ (fun U _ _ => Corr i c (gam i c w) r U) ?_ ?_ ?_
    (fun U _ _ => corr_unique₁ i c _ r) (fun U _ _ => corr_unique₂ i hocc c w r)
  · rintro U V _ _ _ _ f y φ ⟨q, hq, hr, hy, hφ⟩
    refine ⟨fun j m => f (q j m), ⟨fun m j hj hne => by rw [hq.strip m j hj hne],
      fun j hj => by rw [hq.close j hj]⟩, fun m => ?_, fun l => ?_, fun j m hj hm hc => ?_⟩
    · rw [← map_sub, hr m, map_smul, map_sub]
    · rw [← map_add, hy l]
      refine Fin.cases ?_ (fun l => ?_) l <;> simp
    · change _ = f (q j m)
      rw [← hφ j m hj hm hc, ext0, ext0]
      split_ifs <;> simp
  · intro U _ _ y hy
    rw [act_redM_iff] at hy
    obtain ⟨j₀, m₀, hj₀, hm₀, hc₀, hr₀⟩ := vtx_surj r
    obtain ⟨q, hq, hr, hy', h0⟩ := exists_faces i _ _ hy j₀ m₀
    obtain ⟨φ, hφ⟩ := hq.exists_fun c
    have hφr : φ r = 0 := by rw [hr₀, hφ, h0]
    have hext : ext0 (fun v : {v // v ∉ ({r} : Finset (Vert i c))} => φ v.1) = φ := by
      funext v
      by_cases hv : v = r
      · rw [hv, hφr]; simp [ext0]
      · simp [ext0, hv]
    refine ⟨fun v => φ v.1, ?_, q, hq, hr, hy', ?_⟩
    · rw [redLap_iff, hext]; exact hr.harmonic hq hφ
    · rw [hext]; exact hφ
  · intro U _ _ φ hφ
    rw [redLap_iff] at hφ
    obtain ⟨q, hq, hr, hφ', h0⟩ := hφ.exists_rule
    refine ⟨fun l => q (l + 1) k + q (l + 2) k, ?_⟩
    have hy : ∀ l : Fin (n + 1), q l k + q (l + 1) k =
        (Fin.cons 0 (fun l : Fin n => q (l + 1) k + q (l + 2) k) : Fin (n + 1) → U) l := by
      intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h0
      · simp [add_assoc]
    exact ⟨(act_redM_iff _ _ _).2 (hr.fixed hq hy), q, hq, hr, hy, hφ'⟩

theorem minorIdeal_transpose (M : Matrix (Fin n) (Fin n) R) (q : ℕ) :
    minorIdeal M.transpose q = minorIdeal M q := by
  have h : ∀ M : Matrix (Fin n) (Fin n) R, minorIdeal M.transpose q ≤ minorIdeal M q := fun M => by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨f, g, rfl⟩
    rw [← Matrix.det_transpose]
    exact minor_mem M g f
  exact le_antisymm (h M) (by simpa using h M.transpose)

open TutteSandpile in
/-- **Lemma 9.3 of the paper**: the minors of size `n - q` of `M` generate the Fitting ideal `Fitt_q`
of the cokernel of the reduced Laplacian. -/
theorem fitting_sandpile_eq (i : Fin k → Fin n) (hocc : ∀ p, ∃ m, i m = p) (c : Bool)
    (w : Fin k → Rˣ) (r : Vert i c) (q : ℕ) :
    fittingIdeal R (Sandpile (edge i c) (fun m => (w m : R)) {r}) q =
      minorIdeal (redM i (gam i c w)) (n - q) := by
  obtain ⟨e⟩ := coker_redM_equiv i hocc c w r
  have hsymm : (redLap (edge i c) (fun m => (w m : R)) {r}).transpose =
      redLap (edge i c) (fun m => (w m : R)) {r} := by
    ext u v
    simp only [redLap, Matrix.transpose_apply, Matrix.submatrix_apply]
    rw [lap_apply (ends := edge i c) (s := src i c) (t := tgt i c) (fun _ => rfl),
      lap_apply (ends := edge i c) (s := src i c) (t := tgt i c) (fun _ => rfl)]
    exact Finset.sum_congr rfl fun m _ => by ring
  have h1 := fittingIdeal_congr e q
  have h2 : fittingIdeal R (Cok (redM i (gam i c w))) q = minorIdeal (redM i (gam i c w)) (n - q) :=
    (fittingIdeal_coker _ q).trans (minorIdeal_transpose _ _)
  have h3 : fittingIdeal R (Cok (redLap (edge i c) (fun m => (w m : R)) {r})) q =
      fittingIdeal R (Sandpile (edge i c) (fun m => (w m : R)) {r}) q := by
    have hr : LinearMap.range (redLap (edge i c) (fun m => (w m : R)) {r}).transpose.mulVecLin =
        LinearMap.range (redLap (edge i c) (fun m => (w m : R)) {r}).mulVecLin := by rw [hsymm]
    exact fittingIdeal_congr (Submodule.quotEquivOfEq _ _ hr) q
  rw [← h3, ← h1, h2]

end Weighted
