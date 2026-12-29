import JonesFitting.Word
import JonesFitting.Braid

/-!
# Creation and annihilation operators as matrices on spin states

`cr l` is the multiplication by the basis vector `e l` in the exterior algebra of `Fin n → R` and `an l` is
the contraction with the dual vector, both as matrices on spin states. After a rescaling they turn the
matrix of a crossing in TauCeti's spin model into the operator `Spos` or `Sneg` of `Letter.lean`, up to a unit.
-/

open Matrix Finset ExteriorAlgebra TauCeti TauCeti.TemperleyLieb

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrices on spin states. -/
abbrev SpM (R : Type*) (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) R

/-- The matrix of an endomorphism of the exterior algebra. -/
noncomputable def mt : Module.End R (ExteriorAlgebra R (Fin n → R)) ≃ₐ[R] SpM R n :=
  LinearMap.toMatrixAlgEquiv (stateBasis R n)

/-- Multiplication by `e l`. -/
noncomputable def crE (l : Fin n) : Module.End R (ExteriorAlgebra R (Fin n → R)) :=
  LinearMap.mulLeft R (gen1 R l)

/-- The parity matrix. -/
noncomputable def par : SpM R n := mt (hat (R := R) (M := Fin n → R)).toLinearMap

theorem par_mul_par : (par : SpM R n) * par = 1 := by
  rw [par, ← map_mul, ← map_one mt]
  congr 1
  exact LinearMap.ext fun b => hat_hat b

/-- Conjugation by the parity matrix. -/
noncomputable def eps : SpM R n →ₐ[R] SpM R n :=
  AlgHom.ofLinearMap (LinearMap.mulLeft R par ∘ₗ LinearMap.mulRight R par)
    (by simp [par_mul_par]) fun X Y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      calc par * (X * Y * par) = par * (X * 1 * Y * par) := by rw [mul_one]
        _ = _ := by rw [← par_mul_par]; simp only [mul_assoc]

theorem eps_apply (X : SpM R n) : eps X = par * (X * par) := rfl

theorem trace_eps (X : SpM R n) : trace (eps X) = trace X := by
  rw [eps_apply, trace_mul_comm, mul_assoc, par_mul_par, mul_one]

variable (a : Rˣ)

/-- The rescaling `(-a²) ^ l`. -/
def gau (l : Fin n) : Rˣ := (-a ^ 2) ^ (l : ℕ)

/-- The scaled creation operators. -/
noncomputable def alp (l : Fin n) : SpM R n := (gau a l : R) • mt (crE l)

/-- The scaled annihilation operators. -/
noncomputable def gam (l : Fin n) : SpM R n := (((gau a l)⁻¹ : Rˣ) : R) • mt (dd l)

theorem crE_dd (i j : Fin n) : (dd i : Module.End R (ExteriorAlgebra R (Fin n → R))) * crE j +
    crE j * dd i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun b => ?_
  have := dd_gg_mul (R := R) i j b
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
  change dd i (gen1 R j * b) + gen1 R j * dd i b = _
  rw [this]; split_ifs <;> simp

theorem dd_dd (i j : Fin n) (b : Gr R (Fin n)) : dd i (dd j b) = -dd j (dd i b) :=
  CliffordAlgebra.contractLeft_comm _ _ _

theorem dd_self (i : Fin n) (b : Gr R (Fin n)) : dd i (dd i b) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

theorem fermions : Fermions (alp a) (gam a) (eps : SpM R n →ₐ[R] SpM R n) := by
  have hp : ∀ F : Module.End R (ExteriorAlgebra R (Fin n → R)),
      (∀ b, hat (F (hat b)) = -F b) → eps (mt F) = -mt F := by
    intro F hF
    rw [eps_apply, par, ← map_mul, ← map_mul, ← map_neg]
    congr 1
    exact LinearMap.ext fun b => hF b
  have e1 : ∀ i j : Fin n, (crE i : Module.End R (ExteriorAlgebra R (Fin n → R))) * crE j =
      -(crE j * crE i) := fun i j => LinearMap.ext fun b => by
    change gen1 R i * (gen1 R j * b) = -(gen1 R j * (gen1 R i * b))
    rw [← mul_assoc, gg_comm, neg_mul, mul_assoc]
  have e2 : ∀ i : Fin n, (crE i : Module.End R (ExteriorAlgebra R (Fin n → R))) * crE i = 0 :=
    fun i => LinearMap.ext fun b => by
      change gen1 R i * (gen1 R i * b) = 0
      rw [← mul_assoc, gg_mul_self, zero_mul]
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_, fun i => ?_, fun i j => ?_, fun i => ?_,
    fun i => ?_, fun X => ?_⟩
  · rw [alp, alp, smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul, e1, map_neg,
      smul_neg, mul_comm]
  · rw [alp, smul_mul_smul_comm, ← map_mul, e2, map_zero, smul_zero]
  · rw [gam, gam, smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul,
      show (dd i * dd j : Module.End R (ExteriorAlgebra R (Fin n → R))) = -(dd j * dd i) from
        LinearMap.ext fun b => dd_dd i j b, map_neg, smul_neg, mul_comm]
  · rw [gam, smul_mul_smul_comm, ← map_mul,
      show (dd i * dd i : Module.End R (ExteriorAlgebra R (Fin n → R))) = 0 from
        LinearMap.ext fun b => dd_self i b, map_zero, smul_zero]
  · rw [gam, alp, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (gau a j : R), ← smul_add,
      ← map_mul, ← map_mul, ← map_add, crE_dd]
    split_ifs with h
    · subst h; simp
    · simp
  · rw [alp, map_smul, hp, smul_neg]
    intro b
    change hat (gen1 R i * hat b) = -(gen1 R i * b)
    rw [map_mul, hat_gg, hat_hat, neg_mul]
  · rw [gam, map_smul, hp, smul_neg]
    intro b
    rw [hat_dd, hat_hat]
  · rw [eps_apply, eps_apply, ← mul_assoc, ← mul_assoc, par_mul_par, one_mul, mul_assoc,
      par_mul_par, mul_one]

/-! ### The matrix of a crossing -/

theorem dd_list {j : Fin n} (L : List (Gr R (Fin n))) (hL : ∀ b ∈ L, dd j b = 0) (Y : Gr R (Fin n)) :
    dd j (L.prod * Y) = hat L.prod * dd j Y := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.prod_cons, mul_assoc, dd_mul, hL b List.mem_cons_self, zero_mul, zero_add,
      ih fun c hc => hL c (List.mem_cons_of_mem _ hc), map_mul, mul_assoc]

/-- The generator of the Temperley–Lieb algebra in terms of creation and annihilation. -/
theorem spinGenerator_eq (q : Rˣ) {j k : Fin n} (h : (k : ℕ) = j + 1) :
    (spinGenerator q j k : SpM R n) = mt ((crE j - (q : R) • crE k) *
      (dd k - ((q⁻¹ : Rˣ) : R) • dd j) +
        ((q : R) + ((q⁻¹ : Rˣ) : R)) • (crE j * (crE k * (dd k * dd j)))) := by
  have hjk : j ≠ k := by rintro rfl; omega
  have hkj := hjk.symm
  refine mt.symm.injective ?_
  rw [AlgEquiv.symm_apply_apply]
  refine (stateBasis R n).ext fun s => ?_
  have hgen : mt.symm (spinGenerator q j k : SpM R n) (stateBasis R n s) =
      ∑ s', spinGenerator q j k s' s • stateBasis R n s' :=
    Matrix.toLin_self (stateBasis R n) (stateBasis R n) _ s
  obtain ⟨L₁, L₂, hL, h₁, h₂⟩ := finRange_split h
  have hfac : ∀ s' : Fin n → Bool, (∀ l, l ≠ j → l ≠ k → s' l = s l) → stateBasis R n s' =
      (L₁.map (factor s)).prod * (factor s' j * (factor s' k * (L₂.map (factor s)).prod)) := by
    intro s' hs
    have e₁ : L₁.map (factor (R := R) s') = L₁.map (factor s) :=
      List.map_congr_left fun l hl => by simp [factor, hs l (h₁ l hl).1 (h₁ l hl).2]
    have e₂ : L₂.map (factor (R := R) s') = L₂.map (factor s) :=
      List.map_congr_left fun l hl => by simp [factor, hs l (h₂ l hl).1 (h₂ l hl).2]
    rw [stateBasis_eq_prod, hL]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, e₁, e₂]
  have hdl : ∀ i : Fin n, ∀ L : List (Fin n), (∀ l ∈ L, l ≠ i) →
      ∀ b ∈ L.map (factor (R := R) s), dd i b = 0 := by
    intro i L hL' b hb
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
    have h1 : dd i (1 : Gr R (Fin n)) = 0 := by
      have := dd_algebraMap (R := R) i 1; rwa [map_one] at this
    rw [factor]
    split_ifs
    · exact h1
    · have := dd_gg_mul (R := R) i l 1
      rw [mul_one, h1, mul_zero, sub_zero, if_neg (hL' l hl).symm] at this
      exact this
  set P := (L₁.map (factor (R := R) s)).prod with hP
  set Q := (L₂.map (factor (R := R) s)).prod with hQ
  have hPj : ∀ Y, dd j (P * Y) = hat P * dd j Y := dd_list _ (hdl j L₁ fun l hl => (h₁ l hl).1)
  have hPk : ∀ Y, dd k (P * Y) = hat P * dd k Y := dd_list _ (hdl k L₁ fun l hl => (h₁ l hl).2)
  have hPk' : ∀ Y, dd k (hat P * Y) = P * dd k Y := fun Y => by
    have h1 : dd k (hat P * Y) = -hat (dd k (P * hat Y)) := by
      rw [hat_dd, map_mul hat, hat_hat, neg_neg]
    rw [h1, hPk, map_mul hat, hat_hat, hat_dd, hat_hat, mul_neg, neg_neg]
  have hQ0 : ∀ i, (∀ l ∈ L₂, l ≠ i) → dd i Q = 0 := by
    intro i hi
    have h1 : dd i (1 : Gr R (Fin n)) = 0 := by
      have := dd_algebraMap (R := R) i 1; rwa [map_one] at this
    have := dd_list (R := R) (j := i) (L₂.map (factor s)) (hdl i L₂ hi) 1
    rwa [mul_one, h1, mul_zero] at this
  have hQj := hQ0 j fun l hl => (h₂ l hl).1
  have hQk := hQ0 k fun l hl => (h₂ l hl).2
  have hX : ∀ i : Fin n, ∀ Y, gen1 R i * (hat P * Y) = P * (gen1 R i * Y) := fun i Y => by
    rw [← mul_assoc, odd_mul (hat_gg i), hat_hat, mul_assoc]
  have hX' : ∀ i : Fin n, ∀ Y, gen1 R i * (P * Y) = hat P * (gen1 R i * Y) := fun i Y => by
    rw [← mul_assoc, odd_mul (hat_gg i), mul_assoc]
  have hJJ : ∀ (i : Fin n) (Y : Gr R (Fin n)), gen1 R i * (gen1 R i * Y) = 0 := fun i Y => by
    rw [← mul_assoc, gg_mul_self, zero_mul]
  have hKJ : ∀ Y : Gr R (Fin n), gen1 R k * (gen1 R j * Y) = -(gen1 R j * (gen1 R k * Y)) := fun Y => by
    rw [← mul_assoc, gg_comm, neg_mul, mul_assoc]
  have fac : ∀ s' : Fin n → Bool, ∀ l, factor (R := R) s' l = if s' l then 1 else gen1 R l :=
    fun _ _ => rfl
  have hcr : ∀ i Y, (crE i : Module.End R (ExteriorAlgebra R (Fin n → R))) Y = gen1 R i * Y :=
    fun _ _ => rfl
  rw [hgen, sum_spinGenerator q hjk, hfac s fun _ _ _ => rfl,
    hfac _ (fun l hj hk => by simp [Function.update_of_ne hk, Function.update_of_ne hj]),
    hfac _ (fun l hj hk => by simp [Function.update_of_ne hk, Function.update_of_ne hj])]
  have hq := q.inv_mul
  cases hsj : s j <;> cases hsk : s k <;>
    simp only [fac, hsj, hsk, Function.update_self, Function.update_of_ne hjk, ite_true,
      Bool.false_eq_true, ite_false, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.mul_apply, hcr, map_sub, map_smul, hPj, hPk, hPk', dd_gg_mul, hjk,
      hkj, hQj, hQk, hX, hX', hJJ, hKJ, map_neg, mul_neg, mul_zero, sub_zero, zero_sub, mul_sub,
      smul_zero, neg_zero, map_zero, mul_smul_comm, smul_neg, neg_neg, mul_add, add_zero, zero_add,
      spinCap_self, spinCap_true_false, spinCap_false_true, zero_smul] <;>
    match_scalars <;> first | ring | linear_combination hq | linear_combination -hq

/-- `t = a⁻⁴` and its inverse. -/
def tt : R := ((a⁻¹ ^ 4 : Rˣ) : R)

/-- The inverse of `t`. -/
def tinv : R := ((a ^ 4 : Rˣ) : R)

theorem tt_mul_uu : tt a * tinv a = 1 := by
  rw [tt, tinv, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]

theorem crossing_eq {j k : Fin n} (h : (k : ℕ) = j + 1) :
    ((a : R) • (1 : SpM R n) + ((a⁻¹ : Rˣ) : R) • spinGenerator (a ^ 2) j k =
      (a : R) • Spos (tt a) (alp a j) (alp a k) (gam a j) (gam a k)) ∧
    (((a⁻¹ : Rˣ) : R) • (1 : SpM R n) + (a : R) • spinGenerator (a ^ 2) j k =
      ((a⁻¹ : Rˣ) : R) • Sneg (tinv a) (alp a j) (alp a k) (gam a j) (gam a k)) := by
  have hk0 : gau a k = gau a j * (-a ^ 2) := by rw [gau, gau, h, pow_succ]
  have hk : ((gau a k : Rˣ) : R) = (gau a j : R) * -((a : R) ^ 2) := by
    rw [hk0, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
  have hk' : (((gau a k)⁻¹ : Rˣ) : R) = (((gau a j)⁻¹ : Rˣ) : R) * -(((a⁻¹ : Rˣ) : R) ^ 2) := by
    rw [hk0, mul_inv, inv_neg, ← inv_pow, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
  have ht : tt a = ((a⁻¹ : Rˣ) : R) ^ 4 := by rw [tt, Units.val_pow_eq_pow_val]
  have hu : tinv a = (a : R) ^ 4 := by rw [tinv, Units.val_pow_eq_pow_val]
  have hq : ((a ^ 2 : Rˣ) : R) = (a : R) ^ 2 := Units.val_pow_eq_pow_val _ _
  have hq' : (((a ^ 2)⁻¹ : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have hG := (gau a j).mul_inv
  have ha := a.mul_inv
  rw [spinGenerator_eq _ h, Spos, Sneg, ← map_one mt]
  simp only [alp, gam, hk, hk', ht, hu, hq, hq']
  clear hk hk' ht hu hq hq' hk0
  generalize ((gau a j : Rˣ) : R) = G at *
  generalize (((gau a j)⁻¹ : Rˣ) : R) = G' at *
  generalize ((a⁻¹ : Rˣ) : R) = b at *
  generalize (a : R) = c at *
  simp only [← map_smul, ← map_mul, ← map_add, ← map_sub]
  generalize (crE j : Module.End R (ExteriorAlgebra R (Fin n → R))) = A
  generalize (crE k : Module.End R (ExteriorAlgebra R (Fin n → R))) = B
  generalize (dd j : Module.End R (ExteriorAlgebra R (Fin n → R))) = C
  generalize (dd k : Module.End R (ExteriorAlgebra R (Fin n → R))) = D
  have key : ∀ p : ℕ, c ^ p * b ^ p = 1 := fun p => by rw [← mul_pow, ha, one_pow]
  constructor <;> congr 1 <;>
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      smul_smul] <;>
    match_scalars <;> grind only

/-! ### The weighted trace -/

/-- The diagonal matrix with the entry `∏ y l` over the occupied places. -/
def wt (y : Fin n → R) : SpM R n := diagonal fun s => ∏ l ∈ occ s, y l

theorem wt_eq (y : Fin n → R) :
    wt y = mt (ExteriorAlgebra.map (Matrix.toLin' (diagonal y))).toLinearMap := by
  refine mt.symm.injective ?_
  rw [AlgEquiv.symm_apply_apply]
  refine (stateBasis R n).ext fun s => ?_
  have h1 : mt.symm (wt y) (stateBasis R n s) = ∑ s', wt y s' s • stateBasis R n s' :=
    Matrix.toLin_self (stateBasis R n) (stateBasis R n) _ s
  rw [h1, Finset.sum_eq_single s (fun s' _ h => by rw [wt, diagonal_apply_ne _ h, zero_smul])
    (by simp), wt, diagonal_apply_eq]
  change _ = ExteriorAlgebra.map (Matrix.toLin' (diagonal y)) (stateBasis R n s)
  have h2 : ∏ l ∈ occ s, y l = ((List.finRange n).map fun l => if s l then 1 else y l).prod := by
    rw [← List.ofFn_eq_map, List.prod_ofFn, show occ s = univ.filter fun l => s l = false from rfl,
      Finset.prod_filter]
    exact Finset.prod_congr rfl fun l _ => by cases s l <;> simp
  rw [stateBasis_eq_prod, h2, map_list_prod, List.map_map]
  generalize List.finRange n = L
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, ← smul_mul_smul_comm]
    congr 1
    have h3 : diagonal y *ᵥ Pi.single l (1 : R) = y l • Pi.single l 1 := by
      ext i; by_cases hi : i = l <;> simp [Matrix.mulVec, Pi.single_apply, diagonal_apply, hi]
    cases hs : s l
    · simp [factor, hs, ExteriorAlgebra.map_apply_ι, h3]
    · simp [factor, hs]

theorem wt_alp (y : Fin n → R) (l : Fin n) : wt y * alp a l = y l • (alp a l * wt y) := by
  rw [wt_eq, alp, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, smul_comm (y l),
    ← map_smul mt (y l)]
  refine congrArg (fun F => (gau a l : R) • mt F)
    (LinearMap.ext fun b => ?_ : (_ : Module.End R (ExteriorAlgebra R (Fin n → R))) = _)
  change ExteriorAlgebra.map (Matrix.toLin' (diagonal y)) (gen1 R l * b) =
    y l • (gen1 R l * ExteriorAlgebra.map (Matrix.toLin' (diagonal y)) b)
  rw [map_mul, gen1, ExteriorAlgebra.map_apply_ι, ← smul_mul_assoc, ← map_smul]
  congr 2
  ext m; by_cases hi : m = l <;> simp [Matrix.mulVec, Pi.single_apply, diagonal_apply, hi]

theorem wt_gam (y : Fin n → R) (l : Fin n) : gam a l * wt y = y l • (wt y * gam a l) := by
  rw [wt_eq, gam, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, smul_comm (y l),
    ← map_smul mt (y l)]
  refine congrArg (fun F => (((gau a l)⁻¹ : Rˣ) : R) • mt F)
    (LinearMap.ext fun b => ?_ : (_ : Module.End R (ExteriorAlgebra R (Fin n → R))) = _)
  change dd l (ExteriorAlgebra.map (Matrix.toLin' (diagonal y)) b) =
    y l • ExteriorAlgebra.map (Matrix.toLin' (diagonal y)) (dd l b)
  induction b using gr_induction with
  | h1 r => rw [AlgHom.commutes, dd_algebraMap, map_zero, smul_zero]
  | h2 a b ha hb => simp only [map_add, ha, hb, smul_add]
  | h3 r a ha => simp only [map_smul, ha]; rw [smul_comm]
  | h4 i b hb =>
    have h3 : ExteriorAlgebra.map (Matrix.toLin' (diagonal y)) (gen1 R i) = y i • gen1 R i := by
      rw [gen1, ExteriorAlgebra.map_apply_ι, ← map_smul]
      congr 1
      ext m; by_cases hi : m = i <;> simp [Matrix.mulVec, Pi.single_apply, diagonal_apply, hi]
    rw [map_mul, h3, smul_mul_assoc, map_smul, dd_gg_mul, dd_gg_mul, hb, map_sub, map_mul, h3]
    by_cases h : l = i
    · subst h; simp only [ite_true, smul_sub, mul_smul_comm, smul_mul_assoc]
    · simp only [h, ite_false, map_zero, smul_sub, smul_zero, mul_smul_comm, smul_mul_assoc]
      rw [smul_comm]

/-- The trace weighted by `t` for every occupied place, in which the first place must be empty. -/
def otr (X : SpM R (n + 1)) : R := trace (wt (ratio a n) * X)

theorem openTrace_eq (X : SpM R (n + 1)) :
    openTrace (a ^ 2) X = (-((a ^ 2 : Rˣ) : R)) ^ (n + 1) * otr a X := by
  suffices hd : (diagonal fun s : Fin (n + 1) → Bool =>
      spinWeight (a ^ 2) s * if s 0 = true then (1 : R) else 0) =
      (-((a ^ 2 : Rˣ) : R)) ^ (n + 1) • wt (ratio a n) by
    rw [otr, openTrace, ← mul_assoc, openProj, diagonal_mul_diagonal, hd, smul_mul_assoc,
      trace_smul, smul_eq_mul]
  rw [wt, ← diagonal_smul]
  congr 1
  funext s
  have hw : ∀ l, markovWeight (a ^ 2) (s l) =
      -((a ^ 2 : Rˣ) : R) * if s l = false then ((a⁻¹ ^ 4 : Rˣ) : R) else 1 := by
    intro l
    cases s l
    · rw [markovWeight_false]
      simp only [ite_true, neg_mul, ← Units.val_mul]
      congr 2
      rw [← inv_pow, show a⁻¹ ^ 4 = a⁻¹ ^ 2 * a⁻¹ ^ 2 by rw [← pow_add], ← mul_assoc, ← mul_pow,
        mul_inv_cancel, one_pow, one_mul]
    · simp
  have hocc : ∀ y : Fin (n + 1) → R, ∏ l ∈ occ s, y l = ∏ l, if s l = false then y l else 1 := by
    intro y
    rw [← Finset.prod_filter]; rfl
  rw [spinWeight_def, Pi.smul_apply, smul_eq_mul, hocc]
  simp only [hw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc]
  congr 1
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  cases h0 : s 0 <;> simp [ratio, Fin.succ_ne_zero]

theorem otr_eps (X : SpM R (n + 1)) : otr a (eps X) = otr a X := by
  have h : eps (wt (ratio a n)) = wt (R := R) (ratio a n) := by
    rw [eps_apply, wt_eq, par, ← map_mul, ← map_mul]
    congr 1
    refine LinearMap.ext fun b => ?_
    change hat (ExteriorAlgebra.map _ (hat b)) = ExteriorAlgebra.map _ b
    have h1 : ∀ c, hat (ExteriorAlgebra.map (Matrix.toLin' (diagonal (ratio (R := R) a n))) c) =
        ExteriorAlgebra.map (Matrix.toLin' (diagonal (ratio a n))) (hat c) := by
      intro c
      have : (hat).comp (ExteriorAlgebra.map (Matrix.toLin' (diagonal (ratio (R := R) a n)))) =
          (ExteriorAlgebra.map (Matrix.toLin' (diagonal (ratio a n)))).comp hat := by
        refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
        simp [ExteriorAlgebra.map_apply_ι]
      exact DFunLike.congr_fun this c
    rw [h1, hat_hat]
  rw [otr, otr]
  nth_rewrite 1 [← h]
  rw [← map_mul, trace_eps]

/-- The two rules that move an operator around the trace. -/
theorem otr_alp (l : Fin (n + 1)) (X : SpM R (n + 1)) :
    otr a (alp a l * X) = ratio a n l * otr a (X * alp a l) := by
  rw [otr, otr, ← mul_assoc, wt_alp, smul_mul_assoc, trace_smul, smul_eq_mul, mul_assoc,
    trace_mul_comm, mul_assoc]

theorem otr_gam (l : Fin (n + 1)) (X : SpM R (n + 1)) :
    otr a (X * gam a l) = ratio a n l * otr a (gam a l * X) := by
  rw [otr, otr, ← mul_assoc, trace_mul_comm, ← mul_assoc, wt_gam, smul_mul_assoc, trace_smul,
    smul_eq_mul, mul_assoc]

theorem otr_smul (r : R) (X : SpM R (n + 1)) : otr a (r • X) = r * otr a X := by simp [otr]

theorem otr_add (X Y : SpM R (n + 1)) : otr a (X + Y) = otr a X + otr a Y := by simp [otr, mul_add]

theorem otr_neg (X : SpM R (n + 1)) : otr a (-X) = -otr a X := by simp [otr]

theorem otr_sub (X Y : SpM R (n + 1)) : otr a (X - Y) = otr a X - otr a Y := by simp [otr, mul_sub]

end JonesFitting
