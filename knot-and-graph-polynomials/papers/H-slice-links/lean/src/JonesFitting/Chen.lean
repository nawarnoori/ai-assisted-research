import JonesFitting.Families

/-!
# The Chen link

The closure of `(σ₁⁻¹ σ₂ σ₃ σ₄⁻¹ σ₃) ^ 4` on five strands has `d = 4`, and `9` does not divide `c_2`.
The proof evaluates the Markov trace in a ring in which `243 = 0` and `t = 2`, so `x = 3`. There the
trace is a unit times `3 c(3) ≡ 27 c_2`. The trace is computed with lists of natural numbers
modulo `243`, and the kernel of Lean checks this computation (`decide +kernel`, no compiled code).
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory Module LaurentPolynomial

namespace JonesFitting

/-! ### The program -/

/-- One crossing on strands `i`, `i + 1`, acting on a vector with `32` entries. -/
def stepL (i : ℕ) (pos : Bool) (L : List ℕ) : List ℕ :=
  (List.range 32).map fun c =>
    let o := L.getD (c ^^^ (3 <<< i)) 0
    if c.testBit i = c.testBit (i + 1) then L.getD c 0
    else if c.testBit i then (if pos then o else (122 * L.getD c 0 + 122 * o) % 243)
    else (if pos then (2 * o + 242 * L.getD c 0) % 243 else o)

def runL (w : List (ℕ × Bool)) (c : ℕ) : List ℕ :=
  w.foldr (fun l L => stepL l.1 l.2 L) ((List.range 32).map fun k => if k = c then 1 else 0)

/-- The number of zero bits among the first five. -/
def zeroBits (c : ℕ) : ℕ := ((List.range 5).map fun l => if c.testBit l then 0 else 1).sum

def traceL (w : List (ℕ × Bool)) : ℕ :=
  ((List.range 32).map fun c => 2 ^ zeroBits c * (runL w c).getD c 0).sum

def chenL : List (ℕ × Bool) :=
  let u := [(0, false), (1, true), (2, true), (3, false), (2, true)]
  u ++ (u ++ (u ++ u))

theorem traceL_chen : traceL chenL % 243 = 162 := by decide +kernel

/-! ### The states and their codes -/

abbrev St := Fin (4 + 1) → Bool

def code (s : St) : ℕ := ∑ l : Fin 5, if s l then 2 ^ (l : ℕ) else 0

/-- Exchange the entries on the strands `i` and `i + 1`. -/
def sw (i : Fin 4) (s : St) : St :=
  Function.update (Function.update s i.castSucc (s i.succ)) i.succ (s i.castSucc)

theorem code_lt : ∀ s : St, code s < 32 := by decide +kernel

theorem code_testBit : ∀ (s : St) (l : Fin 5), (code s).testBit l = s l := by decide +kernel

theorem code_sw : ∀ (i : Fin 4) (s : St), s i.castSucc ≠ s i.succ →
    code (sw i s) = code s ^^^ (3 <<< (i : ℕ)) := by decide +kernel

theorem code_injective : Function.Injective code := by
  intro s s' h
  funext l
  rw [← code_testBit s l, ← code_testBit s' l, h]

theorem code_surj : ∀ c ∈ Finset.range 32, ∃ s : St, code s = c := by decide +kernel

theorem sum_code {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ s : St, f (code s) = ((List.range 32).map f).sum := by
  have h : ∑ s : St, f (code s) = ∑ c ∈ Finset.range 32, f c :=
    Finset.sum_bij (fun s _ => code s) (fun s _ => Finset.mem_range.2 (code_lt s))
      (fun s _ s' _ h => code_injective h)
      (fun c hc => by obtain ⟨s, hs⟩ := code_surj c hc; exact ⟨s, Finset.mem_univ _, hs⟩)
      (fun _ _ => rfl)
  rw [h]; rfl

/-! ### The crossings act as in the program -/

section eval

variable {R : Type*} [CommRing R] (a : Rˣ)

/-- One crossing with `t = a⁻⁴` and `t' = a⁴`. -/
def stepF (i : Fin 4) (pos : Bool) (v : St → R) : St → R := fun s =>
  if s i.castSucc = s i.succ then v s
  else if s i.castSucc then (if pos then v (sw i s)
    else (1 - (a : R) ^ 4) * v s + (a : R) ^ 4 * v (sw i s))
  else (if pos then ((a⁻¹ : Rˣ) : R) ^ 4 * v (sw i s) + (1 - ((a⁻¹ : Rˣ) : R) ^ 4) * v s
    else v (sw i s))

/-- The diagonal change of basis. -/
def gg (s : St) : Rˣ := ∏ l : Fin 5, if s l then (a ^ 2) ^ (l : ℕ) else 1

theorem spin_mulVec (i : Fin 4) (v : St → R) (s : St) :
    (spinGenerator (a ^ 2) i.castSucc i.succ *ᵥ v) s =
      if s i.castSucc = s i.succ then 0
      else if s i.castSucc then -(a : R) ^ 2 * v s + v (sw i s)
      else v (sw i s) - ((a⁻¹ : Rˣ) : R) ^ 2 * v s := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  let X : Matrix St St R := Matrix.of fun s _ => v s
  have h := spinGenerator_mul_apply (a ^ 2) (j := i.castSucc) (k := i.succ) X s s
  have h0 : ((spinGenerator (a ^ 2) i.castSucc i.succ : Matrix St St R) * X) s s =
    (spinGenerator (a ^ 2) i.castSucc i.succ *ᵥ v) s := rfl
  rw [← h0, h]
  have hself : ∀ b c, s i.castSucc = b → s i.succ = c →
      Function.update (Function.update s i.castSucc b) i.succ c = s := by
    rintro _ _ rfl rfl; simp
  have hab : (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, a.mul_inv, one_pow]
  have hinv : (((a ^ 2)⁻¹ : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  simp only [Fintype.sum_bool, X, of_apply]
  cases h1 : s i.castSucc <;> cases h2 : s i.succ
  · simp
  · rw [hself false true h1 h2, show Function.update (Function.update s i.castSucc true) i.succ false
      = sw i s by rw [sw, h1, h2]]
    simp [hinv]; ring
  · rw [hself true false h1 h2, show Function.update (Function.update s i.castSucc false) i.succ true
      = sw i s by rw [sw, h1, h2]]
    simp [hinv]
    linear_combination v (sw i s) * hab
  · simp

theorem gg_sw (i : Fin 4) (s : St) (h1 : s i.castSucc = true) (h2 : s i.succ = false) :
    gg a (sw i s) = a ^ 2 * gg a s := by
  have key : ∀ (i : Fin 4) (s : St), s i.castSucc = true → s i.succ = false →
      (∑ l : Fin 5, if sw i s l then (l : ℕ) else 0) = 1 + ∑ l : Fin 5, if s l then (l : ℕ) else 0 := by
    decide +kernel
  have hg : ∀ s : St, gg a s = (a ^ 2) ^ (∑ l : Fin 5, if s l then (l : ℕ) else 0) := by
    intro s
    rw [gg, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [hg, hg, key i s h1 h2, pow_add, pow_one]

theorem sw_sw (i : Fin 4) (s : St) : sw i (sw i s) = s := by
  revert i s; decide +kernel

theorem gg_sw' (i : Fin 4) (s : St) (h1 : s i.castSucc = false) (h2 : s i.succ = true) :
    (gg a (sw i s) : R) = ((a⁻¹ : Rˣ) : R) ^ 2 * gg a s := by
  have h := gg_sw a i (sw i s) (by simp [sw, h2, Function.update_of_ne (Fin.castSucc_lt_succ).ne])
    (by simp [sw, h1])
  rw [sw_sw] at h
  rw [h, Units.val_mul, Units.val_pow_eq_pow_val, ← mul_assoc, ← mul_pow, a.inv_mul, one_pow,
    one_mul]

/-- The operator of a braid in the spin model. -/
noncomputable def SP (b : BraidGroup (4 + 1)) : Matrix St St R :=
  spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
    (jones (4 + 1) a b : TemperleyLieb R (jonesDelta a) (4 + 1))

theorem SP_letter (i : Fin 4) (pos : Bool) (v : St → R) :
    SP a (BraidGroup.sigma (n := 4 + 1) i ^ ((if pos then 1 else -1 : ℤˣ) : ℤ)) *ᵥ
      (fun s => gg a s * v s) =
        fun s => ((if pos then a else a⁻¹ : Rˣ) : R) * (gg a s * stepF a i pos v s) := by
  have hE : spinRep (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
      (e (jonesDelta a) (n := 4 + 1) i) = spinGenerator (a ^ 2) i.castSucc i.succ := spinRep_e _ _ _
  have hab := a.mul_inv
  have h4 : (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  cases pos
  · funext s
    change _ = ((a⁻¹ : Rˣ) : R) * _
    rw [SP, ite_eq_right (by simp), Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv,
      jones_sigma, jonesUnit_inv_val, crossing_def, map_add, map_smul, map_smul, map_one, hE,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, spin_mulVec, stepF]
    cases h1 : s i.castSucc <;> cases h2 : s i.succ
    · simp
    · simp only [Bool.false_eq_true, ite_false, gg_sw' a i s h1 h2]
      set A := (a : R)
      set B := ((a⁻¹ : Rˣ) : R)
      set g := (gg a s : R)
      linear_combination (B * g * v (sw i s) - B * g * v s) * hab
    · simp only [Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true, gg_sw a i s h1 h2,
        Units.val_mul, Units.val_pow_eq_pow_val]
      set A := (a : R)
      set B := ((a⁻¹ : Rˣ) : R)
      set g := (gg a s : R)
      linear_combination (A ^ 3 * g * v s - A ^ 3 * g * v (sw i s)) * hab
    · simp
  · funext s
    change _ = (a : R) * _
    rw [SP, ite_eq_left rfl, Units.val_one, _root_.zpow_one,
      jones_sigma, jonesUnit_val, crossing_def, map_add, map_smul, map_smul, map_one, hE,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, spin_mulVec, stepF]
    cases h1 : s i.castSucc <;> cases h2 : s i.succ
    · simp
    · simp only [Bool.false_eq_true, ite_false, ite_true, gg_sw' a i s h1 h2]
      set A := (a : R)
      set B := ((a⁻¹ : Rˣ) : R)
      set g := (gg a s : R)
      linear_combination (B ^ 3 * g * v s - B ^ 3 * g * v (sw i s)) * hab
    · simp only [Bool.true_eq_false, ite_false, ite_true, gg_sw a i s h1 h2,
        Units.val_mul, Units.val_pow_eq_pow_val]
      set A := (a : R)
      set B := ((a⁻¹ : Rˣ) : R)
      set g := (gg a s : R)
      linear_combination (A * g * v (sw i s) - A * g * v s) * hab
    · simp

/-- The list `L` holds the values of `v`, read in `R`. -/
def Rep (L : List ℕ) (v : St → R) : Prop := ∀ s, v s = ((L.getD (code s) 0 : ℕ) : R)

variable (h243 : (243 : R) = 0) (ht : ((a⁻¹ : Rˣ) : R) ^ 4 = 2)

include h243 in
theorem cast_mod (k : ℕ) : ((k % 243 : ℕ) : R) = k := by
  conv_rhs => rw [← Nat.div_add_mod k 243]
  push_cast; rw [h243]; ring

include h243 ht in
theorem a_pow_four : (a : R) ^ 4 = 122 := by
  have h : (a : R) ^ 4 * ((a⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, a.mul_inv, one_pow]
  rw [ht] at h
  linear_combination 122 * h - (a : R) ^ 4 * h243

include h243 ht in
theorem rep_step {L : List ℕ} {v : St → R} (h : Rep L v) (i : Fin 4) (pos : Bool) :
    Rep (stepL i pos L) (stepF a i pos v) := by
  intro s
  have h1 : (stepL i pos L).getD (code s) 0 =
      (fun c => let o := L.getD (c ^^^ (3 <<< (i : ℕ))) 0
        if c.testBit i = c.testBit (i + 1) then L.getD c 0
        else if c.testBit i then (if pos then o else (122 * L.getD c 0 + 122 * o) % 243)
        else (if pos then (2 * o + 242 * L.getD c 0) % 243 else o)) (code s) := by
    rw [stepL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (code_lt s)]
    rfl
  have h2 : (code s).testBit i = s i.castSucc := code_testBit s i.castSucc
  have h3 : (code s).testBit (i + 1) = s i.succ := code_testBit s i.succ
  rw [h1]
  simp only [h2, h3, stepF]
  by_cases h4 : s i.castSucc = s i.succ
  · rw [ite_eq_left h4, ite_eq_left h4]; exact h s
  · rw [ite_eq_right h4, ite_eq_right h4, ← code_sw i s h4]
    have h5 := h (sw i s)
    have h6 := h s
    cases s i.castSucc <;> cases pos <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, cast_mod h243] <;>
      simp only [h5, h6, ht, a_pow_four a h243 ht] <;> push_cast
    · linear_combination (-((L.getD (code s) 0 : ℕ) : R)) * h243
    · linear_combination (-((L.getD (code s) 0 : ℕ) : R)) * h243

/-- The unit that a word contributes. -/
def uu (w : List (Fin 4 × Bool)) : Rˣ := (w.map fun l => if l.2 then a else a⁻¹).prod

include h243 ht in
/-- The operator of a word acts on a basis vector as the program does. -/
theorem run_word (w : List (Fin 4 × Bool)) (s₀ : St) :
    ∃ v : St → R, Rep (runL (w.map fun l => ((l.1 : ℕ), l.2)) (code s₀)) v ∧
      SP a (BraidWord.toBraid (n := 4 + 1) (w.map fun l => (l.1, if l.2 then 1 else -1))) *ᵥ
        (fun s => gg a s * if s = s₀ then 1 else 0) = fun s => uu a w * (gg a s * v s) := by
  induction w with
  | nil =>
    refine ⟨fun s => if s = s₀ then 1 else 0, fun s => ?_, ?_⟩
    · have : (runL ([].map fun l : Fin 4 × Bool => ((l.1 : ℕ), l.2)) (code s₀)).getD (code s) 0 =
          if code s = code s₀ then 1 else 0 := by
        rw [List.map_nil, runL, List.foldr_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (code_lt s)]
        rfl
      rw [this]
      simp only [code_injective.eq_iff]
      split_ifs <;> simp
    · rw [List.map_nil, BraidWord.toBraid_nil, SP, map_one, Units.val_one, map_one,
        Matrix.one_mulVec]
      simp [uu]
  | cons l w ih =>
    obtain ⟨v, h1, h2⟩ := ih
    have h3 := SP_letter a l.1 l.2 v
    refine ⟨stepF a l.1 l.2 v, rep_step a h243 ht h1 l.1 l.2, ?_⟩
    have h4 : SP a (BraidWord.toBraid (n := 4 + 1)
        ((l :: w).map fun l => (l.1, if l.2 then 1 else -1))) =
        SP a (BraidGroup.sigma (n := 4 + 1) l.1 ^ ((if l.2 then 1 else -1 : ℤˣ) : ℤ)) *
        SP a (BraidWord.toBraid (n := 4 + 1) (w.map fun l => (l.1, if l.2 then 1 else -1))) := by
      rw [List.map_cons, BraidWord.toBraid_cons, SP, map_mul, Units.val_mul, map_mul]; rfl
    have h5 : (fun s => (uu a w : R) * (gg a s * v s)) = (uu a w : R) • fun s => (gg a s : R) * v s := rfl
    rw [h4, ← Matrix.mulVec_mulVec, h2, h5, Matrix.mulVec_smul, h3]
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, uu, List.map_cons, List.prod_cons, Units.val_mul]; ring

theorem spinWeight_code (s : St) :
    spinWeight (a ^ 2) s = (-(a : R) ^ 2) ^ 5 * (((a⁻¹ : Rˣ) : R) ^ 4) ^ zeroBits (code s) := by
  have hab := a.mul_inv
  have hinv : (((a ^ 2)⁻¹ : Rˣ) : R) = (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 4 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    have : (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
    linear_combination (-((a⁻¹ : Rˣ) : R) ^ 2) * this
  have h1 : ∀ b : Bool, markovWeight (a ^ 2) b =
      -(a : R) ^ 2 * (((a⁻¹ : Rˣ) : R) ^ 4) ^ (if b then 0 else 1) := by
    intro b
    cases b
    · rw [markovWeight_false, hinv]; simp
    · rw [markovWeight_true]; simp
  have h2 : zeroBits (code s) = ∑ l : Fin 5, if s l then 0 else 1 := by
    have : zeroBits (code s) = ∑ l : Fin 5, if (code s).testBit l then 0 else 1 := by
      rw [Fin.sum_univ_five]; simp [zeroBits, List.range_succ]; ring
    rw [this]
    exact Finset.sum_congr rfl fun l _ => by rw [code_testBit]
  rw [spinWeight_def, h2, ← Finset.prod_pow_eq_pow_sum]
  simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

include h243 ht in
/-- The Markov trace of a word on five strands is a unit times the number of the program. -/
theorem markovTrace_word (w : List (Fin 4 × Bool)) : ∃ U : Rˣ,
    markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
      (jones (4 + 1) a (BraidWord.toBraid (n := 4 + 1) (w.map fun l => (l.1, if l.2 then 1 else -1))) :
        TemperleyLieb R (jonesDelta a) (4 + 1)) =
      U * ((traceL (w.map fun l => ((l.1 : ℕ), l.2)) : ℕ) : R) := by
  refine ⟨(-(a ^ 2)) ^ 5 * uu a w, ?_⟩
  rw [markovTrace_apply]
  change trace (diagonal (spinWeight (a ^ 2)) * SP a _) = _
  have hrun := run_word a h243 ht w
  have hsum := sum_code (fun c => 2 ^ zeroBits c *
    (runL (w.map fun l => ((l.1 : ℕ), l.2)) c).getD c 0)
  rw [← traceL] at hsum
  rw [← hsum]
  generalize runL (w.map fun l => ((l.1 : ℕ), l.2)) = F at hrun ⊢
  generalize SP a (BraidWord.toBraid (n := 4 + 1)
      (w.map fun l => (l.1, if l.2 then 1 else -1))) = Y at hrun ⊢
  have hdiag : ∀ s : St, Y s s = uu a w * (((F (code s)).getD (code s) 0 : ℕ) : R) := by
    intro s
    obtain ⟨v, h1, h2⟩ := hrun s
    have h3 := congrFun h2 s
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp),
      ite_eq_left rfl, mul_one] at h3
    rw [← h1 s]
    refine (gg a s).isUnit.mul_right_cancel ?_
    rw [h3]; ring
  rw [Matrix.trace, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, hdiag, spinWeight_code, ht]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

end eval

/-! ### A ring in which `243 = 0` and `2` has a fourth root -/

noncomputable def poly243 : Polynomial (ZMod 243) := Polynomial.X ^ 4 - Polynomial.C 2

abbrev Ring243 : Type := AdjoinRoot poly243

theorem ring243_zero : (243 : Ring243) = 0 := by
  have h : (243 : ZMod 243) = 0 := by decide
  have h1 := congrArg (AdjoinRoot.of poly243) h
  have h2 : AdjoinRoot.of poly243 (243 : ZMod 243) = 243 := map_ofNat _ 243
  rwa [h2, map_zero] at h1

theorem ring243_root : (AdjoinRoot.root poly243) ^ 4 = 2 := by
  have h := AdjoinRoot.eval₂_root poly243
  rw [poly243, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [← poly243] at h
  have h2 : AdjoinRoot.of poly243 (2 : ZMod 243) = 2 := map_ofNat _ 2
  rw [h2] at h
  exact sub_eq_zero.1 h

theorem ring243_ne : (162 : Ring243) ≠ 0 := by
  have hm : poly243.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have : Nontrivial (ZMod 243) := ⟨0, 1, by decide⟩
  have h162 : (162 : ZMod 243) ≠ 0 := by decide
  intro h
  have h1 : AdjoinRoot.mk poly243 (Polynomial.C (162 : ZMod 243)) = 0 := by
    have h2 : AdjoinRoot.of poly243 (162 : ZMod 243) = 162 := map_ofNat _ 162
    rw [AdjoinRoot.mk_C, h2]; exact h
  rw [AdjoinRoot.mk_eq_zero] at h1
  refine hm.not_dvd_of_degree_lt (Polynomial.C_ne_zero.2 h162) ?_ h1
  rw [Polynomial.degree_C h162, poly243, Polynomial.degree_X_pow_sub_C (by norm_num)]
  norm_num

/-- The unit `a` with `a⁻⁴ = 2`. -/
noncomputable def a243 : Ring243ˣ :=
  ((isUnit_pow_iff (n := 4) (by norm_num)).1 (by
    rw [ring243_root]
    refine IsUnit.of_mul_eq_one 122 ?_
    linear_combination ring243_zero) : IsUnit (AdjoinRoot.root poly243)).unit⁻¹

theorem a243_inv : ((a243⁻¹ : Ring243ˣ) : Ring243) ^ 4 = 2 := by
  rw [a243, inv_inv, IsUnit.unit_spec, ring243_root]

/-! ### The Chen link -/

def chenF : List (Fin 4 × Bool) :=
  let u := [(0, false), (1, true), (2, true), (3, false), (2, true)]
  u ++ (u ++ (u ++ u))

/-- The braid word `(σ₁⁻¹ σ₂ σ₃ σ₄⁻¹ σ₃) ^ 4`. -/
def chen : BraidWord (4 + 1) := chenF.map fun l => (l.1, if l.2 then 1 else -1)

theorem chen_eq : chen =
    let u : BraidWord (4 + 1) := [(0, -1), (1, 1), (2, 1), (3, -1), (2, 1)]
    u ++ (u ++ (u ++ u)) := rfl

/-- `9` does not divide `c_2` for the Chen link. -/
theorem chen_coeff_two (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion chen.closure.jonesPolynomial m c) (h0 : (81 : ℤ) ∣ c.coeff 0)
    (h1 : (27 : ℤ) ∣ c.coeff 1) (h3 : (3 : ℤ) ∣ c.coeff 3) : ¬ (9 : ℤ) ∣ c.coeff 2 := by
  intro h2
  have hz := ring243_zero
  obtain ⟨U, hU⟩ := markovTrace_word a243 hz a243_inv chenF
  have hmod : ((traceL (chenF.map fun l => ((l.1 : ℕ), l.2)) : ℕ) : Ring243) = 162 := by
    have h4 : (chenF.map fun l => ((l.1 : ℕ), l.2)) = chenL := rfl
    rw [h4, ← cast_mod hz, traceL_chen]; norm_num
  rw [hmod] at hU
  have h5 := BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial a243 chen
  rw [MarkovBraid.jonesTrace_def] at h5
  have hc : LaurentPolynomial.eval₂ (Int.castRingHom Ring243) (a243⁻¹ ^ 2)
      (c.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2 + 1)) =
      c.eval₂ (Int.castRingHom Ring243) 3 := by
    have e : ((LaurentPolynomial.eval₂ (Int.castRingHom Ring243) (a243⁻¹ ^ 2)).comp
        (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 2 + 1))) =
        Polynomial.eval₂RingHom (Int.castRingHom Ring243) 3 := by
      refine Polynomial.ringHom_ext (fun r => by simp) ?_
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_add,
        map_one, LaurentPolynomial.eval₂_T]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul,
        Units.val_pow_eq_pow_val, a243_inv]
      norm_num
    exact RingHom.congr_fun e c
  have hd : jonesDelta a243 = -(a243 : Ring243) ^ 2 * 3 := by
    have hab : (a243 : Ring243) ^ 2 * ((a243⁻¹ : Ring243ˣ) : Ring243) ^ 2 = 1 := by
      rw [← mul_pow, a243.mul_inv, one_pow]
    rw [jonesDelta_def]
    linear_combination (((a243⁻¹ : Ring243ˣ) : Ring243) ^ 2) * hab -
      (a243 : Ring243) ^ 2 * a243_inv
  -- `3 c(3)` is zero modulo `243`
  have h6 : 3 * c.eval₂ (Int.castRingHom Ring243) 3 = 0 := by
    obtain ⟨y0, h0⟩ := h0
    obtain ⟨y1, h1⟩ := h1
    obtain ⟨y2, h2⟩ := h2
    obtain ⟨y3, h3⟩ := h3
    have e : c = c.divX.divX.divX.divX * Polynomial.X ^ 4 + Polynomial.C (c.coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C (c.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (c.coeff 1) * Polynomial.X +
        Polynomial.C (c.coeff 0) := by
      have e0 := Polynomial.divX_mul_X_add c
      have e1 := Polynomial.divX_mul_X_add c.divX
      have e2 := Polynomial.divX_mul_X_add c.divX.divX
      have e3 := Polynomial.divX_mul_X_add c.divX.divX.divX
      simp only [Polynomial.coeff_divX] at e1 e2 e3
      simp only [Nat.reduceAdd, zero_add] at e1 e2 e3
      linear_combination -e0 - Polynomial.X * e1 - Polynomial.X ^ 2 * e2 - Polynomial.X ^ 3 * e3
    rw [e, h0, h1, h2, h3]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.eval₂_X_pow]
    simp only [eq_intCast]
    push_cast
    linear_combination (c.divX.divX.divX.divX.eval₂ (Int.castRingHom Ring243) 3 + y3 + y2 + y1 + y0)
      * hz
  have h7 : jonesDelta a243 * LaurentPolynomial.eval₂ (Int.castRingHom Ring243) (a243⁻¹ ^ 2)
      chen.closure.jonesPolynomial = 0 := by
    rw [hV, map_mul, hc, hd]
    linear_combination (-(a243 : Ring243) ^ 2 * LaurentPolynomial.eval₂ (Int.castRingHom Ring243)
      (a243⁻¹ ^ 2) (T m)) * h6
  rw [h7] at h5
  have h8 := (Units.mul_right_eq_zero _).1 h5
  have h9 : (U : Ring243) * 162 = 0 := hU.symm.trans h8
  exact ring243_ne ((Units.mul_right_eq_zero U).1 h9)

/-- The Burau matrix of a generator modulo `3`, as an explicit matrix. -/
def SM (i : Fin 4) : Matrix (Fin 5) (Fin 5) (ZMod 3) :=
  1 + Matrix.of fun (j k : Fin 5) => (uv (ZMod 3) 5 i j) *
    ((if (k : ℕ) = i then 1 else 0) - (if (k : ℕ) = i + 1 then 1 else 0))

theorem SM_cube : ∀ i : Fin 4, SM i * SM i * SM i = 1 := by decide +kernel

theorem SM_chen : ∀ P, P = SM 0 * SM 0 * SM 1 * SM 2 * (SM 3 * SM 3) * SM 2 →
    P * (P * (P * P)) = 1 := by
  rintro _ rfl; decide +kernel

theorem b3_chen : b3 chen.toBraid = 1 := by
  have hS : ∀ i : Fin 4, b3 (BraidGroup.sigma (n := 4 + 1) i) = SM i := by
    intro i
    refine Matrix.mulVec_injective (funext fun y => ?_)
    rw [b3_sigma_mulVec, om_uv (by omega)]
    funext j
    rw [SM, Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, of_apply,
      mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    have e1 : (∑ k : Fin 5, if (k : ℕ) = i then y k else 0) = y ⟨i, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin 5)]
      · simp
      · intro k _ hk; rw [ite_eq_right]; intro h; exact hk (Fin.ext h)
      · simp
    have e2 : (∑ k : Fin 5, if (k : ℕ) = i + 1 then y k else 0) = y ⟨i + 1, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin 5)]
      · simp
      · intro k _ hk; rw [ite_eq_right]; intro h; exact hk (Fin.ext h)
      · simp
    rw [e1, e2]; ring
  have hinv : ∀ i : Fin 4, b3 (BraidGroup.sigma (n := 4 + 1) i)⁻¹ = SM i * SM i := by
    intro i
    have h1 : SM i * SM i * SM i = 1 := SM_cube i
    have h2 := b3_mul (BraidGroup.sigma (n := 4 + 1) i) (BraidGroup.sigma (n := 4 + 1) i)⁻¹
    rw [mul_inv_cancel, b3_one, hS] at h2
    calc _ = SM i * SM i * SM i * b3 (BraidGroup.sigma (n := 4 + 1) i)⁻¹ := by rw [h1, one_mul]
      _ = SM i * SM i := by rw [mul_assoc, ← h2, mul_one]
  have hu : b3 (BraidWord.toBraid ([(0, -1), (1, 1), (2, 1), (3, -1), (2, 1)] : BraidWord (4 + 1))) =
      SM 0 * SM 0 * SM 1 * SM 2 * (SM 3 * SM 3) * SM 2 := by
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one,
      _root_.zpow_neg_one, _root_.zpow_one, b3_mul, mul_assoc]
    rw [← mul_assoc (SM 0), ← hinv 0, ← mul_assoc (SM 3), ← hinv 3, ← hS 1, ← hS 2]
  rw [chen_eq]
  simp only [BraidWord.toBraid_append, b3_mul]
  exact SM_chen _ hu

end JonesFitting
