import JonesFitting.Residue

/-!
# Theorem 1.8 of the paper for closures of braid words

`lamP w k` is the sum (44) of the paper over the crossings of a braid word, for four colourings `k`.
For a link with `d = 4` the residue `ρ = (c₂ / 3) / (c₄ - c₂ / 3)` modulo `3` is `-λ²`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries Module

set_option autoImplicit false

namespace JonesFitting

variable {n : ℕ}

/-! ### The explicit sum -/

/-- The region coordinates of a colouring: `a(0) = 0` and `a(l) = k(l) - a(l-1)`, where `k(1), k(2), …` are
the colours of the strands from left to right. -/
def region (y : Fin (n + 1) → ZMod 3) : ℕ → ZMod 3
  | 0 => 0
  | l + 1 => (if h : l < n + 1 then y ⟨l, h⟩ else 0) - region y l

/-- The colours of the strands next to the crossing number `m` of the word, for a colouring `y` of the
strands at the bottom: the image of `y` under the inverse of the part of the word to the left. -/
def level (w : BraidWord (n + 1)) (y : Fin (n + 1) → ZMod 3) (m : ℕ) : Fin (n + 1) → ZMod 3 :=
  b3 (BraidWord.toBraid (w.take m))⁻¹ *ᵥ y

/-- The sum (44) of the paper: the sum over all crossings of the sign times
`det (a₁(r-1) - a₁(r), a₁(r) - a₁(r+1); a₂(r-1) - a₂(r), a₂(r) - a₂(r+1)) · det (k₃(r), k₃(r+1); k₄(r), k₄(r+1))`.
Here `r = i + 1` for the letter `σ_i`, because Lean counts the strands from `0`. -/
def lamP (w : BraidWord (n + 1)) (k : Fin 4 → Fin (n + 1) → ZMod 3) : ZMod 3 :=
  ∑ m : Fin w.length,
    let i : ℕ := (w.get m).1
    let a : Fin 4 → ℕ → ZMod 3 := fun j => region (level w (k j) m)
    let left : Fin (n + 1) := ⟨i, by have := (w.get m).1.2; omega⟩
    let right : Fin (n + 1) := ⟨i + 1, by have := (w.get m).1.2; omega⟩
    (((w.get m).2 : ℤ) : ZMod 3) *
      (det !![a 0 i - a 0 (i + 1), a 0 (i + 1) - a 0 (i + 2);
              a 1 i - a 1 (i + 1), a 1 (i + 1) - a 1 (i + 2)] *
       det !![level w (k 2) m left, level w (k 2) m right;
              level w (k 3) m left, level w (k 3) m right])

theorem region_eq (y : Fin (n + 1) → ZMod 3) : region y = reg y := by
  funext l
  induction l with
  | zero => rfl
  | succ l ih => rw [region, reg, ih]

theorem reg_col (a : ℕ → ZMod 3) (h0 : a 0 = 0) : ∀ k ≤ n + 1, reg (col a : Fin (n + 1) → ZMod 3) k = a k := by
  intro k
  induction k with
  | zero => intro _; exact h0.symm
  | succ k ih =>
    intro hk
    have hk' : k < n + 1 := by omega
    rw [reg, dite_eq_left hk', ih (by omega), col]; ring

/-- The tensor `Q` as one sum over the crossings. -/
theorem QQ_sum (w : BraidWord (n + 1)) : ∀ a₁ a₂ a₃ a₄ : ℕ → ZMod 3, QQ w a₁ a₂ a₃ a₄ =
    ∑ m : Fin w.length, sgn (ZMod 3) (w.get m) * cross (w.get m).1 (after (w.take m) a₁)
      (after (w.take m) a₂) (after (w.take m) a₃) (after (w.take m) a₄) := by
  induction w with
  | nil => intros; rfl
  | cons l w ih =>
    intro a₁ a₂ a₃ a₄
    rw [QQ, ih]
    exact (Fin.sum_univ_succ (n := w.length) fun m : Fin (w.length + 1) =>
      sgn (ZMod 3) ((l :: w).get m) * cross ((l :: w).get m).1 (after ((l :: w).take m) a₁)
        (after ((l :: w).take m) a₂) (after ((l :: w).take m) a₃) (after ((l :: w).take m) a₄)).symm

/-- **The sum (44) is the tensor `Q`** on the region coordinates of the four colourings. -/
theorem lamP_eq (w : BraidWord (n + 1)) (k : Fin 4 → Fin (n + 1) → ZMod 3) :
    lamP w k = QQ w (reg (k 0)) (reg (k 1)) (reg (k 2)) (reg (k 3)) := by
  rw [QQ_sum, lamP]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hi := (w.get m).1.2
  have h1 : ∀ j, level w (k j) m = col (after (w.take m) (reg (k j))) := fun j => by
    rw [← binv_col, col_reg]; rfl
  have h2 : ∀ j, ∀ l ≤ n + 1, region (level w (k j) m) l = after (w.take m) (reg (k j)) l := by
    intro j l hl
    rw [region_eq, h1]
    exact reg_col _ (after_zero _ _) l hl
  simp only [det_fin_two_of]
  rw [h2 0 _ (by omega), h2 0 _ (by omega), h2 0 _ (by omega), h2 1 _ (by omega), h2 1 _ (by omega),
    h2 1 _ (by omega), h1 2, h1 3]
  simp only [col, cross, sgn, show ∀ i : ℕ, i + 1 + 1 = i + 2 from fun _ => rfl]

/-! ### Bases -/

theorem Bas.of_indep {w : BraidWord (n + 1)} {d : ℕ} (hd : fx w.toBraid = d + 1)
    {a : Fin d → ℕ → ZMod 3} (ha : Fix0 w a)
    (hli : LinearIndependent (ZMod 3) fun j => (col (a j) : Fin (n + 1) → ZMod 3)) : Bas w a := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hY : ∀ c : Fin d → ZMod 3, YY n a *ᵥ c = ∑ j, c j • (col (a j) : Fin (n + 1) → ZMod 3) := by
    intro c; ext k
    simp only [Matrix.mulVec, dotProduct, YY, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let y : Fin d → fix0 w.toBraid := fun j => ⟨col (a j), mem_fix.2 (by
      have := col_burau w (a j); rwa [ha.fixed] at this), by
      change col (a j) (0 : Fin (n + 1)) = 0
      simp [col, ha.zero, ha.one]⟩
  have hy : LinearIndependent (ZMod 3) y :=
    LinearIndependent.of_comp (fix0 w.toBraid).subtype hli
  refine ⟨ha, ?_, ?_⟩
  · have hker : LinearMap.ker (YY n a).mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c h
      rw [Matrix.mulVecLin_apply, hY] at h
      exact funext (Fintype.linearIndependent_iff.1 hli c h)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
  · intro z hz hz0
    have htop := hy.span_eq_top_of_card_eq_finrank' (by rw [finrank_fix0 _ hd, Fintype.card_fin])
    have hz' : (⟨z, mem_fix.2 hz, hz0⟩ : fix0 w.toBraid) ∈ Submodule.span (ZMod 3) (Set.range y) := by
      rw [htop]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).1 hz'
    refine ⟨c, ?_⟩
    rw [hY]
    have := congrArg Subtype.val hc
    simpa [y] using this.symm

/-- The colourings of the closed braid that the paper uses: `k₁, …, k₄` is a basis of the space of the
`3`-colourings whose alternating sum at the bottom is `0`. For `d = 4` this space has dimension `4`, so
it is enough to ask for independence. -/
structure PaperBasis (w : BraidWord (n + 1)) (k : Fin 4 → Fin (n + 1) → ZMod 3) : Prop where
  fixed : ∀ j, b3 w.toBraid *ᵥ k j = k j
  alt : ∀ j, ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * k j i = 0
  indep : LinearIndependent (ZMod 3) k

theorem alt_one (hn : Even n) : ∑ i : Fin (n + 1), (-1 : ZMod 3) ^ (i : ℕ) = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ZMod 3) ^ i), Finset.sum_range_succ]
  have : ∀ m : ℕ, ∑ i ∈ Finset.range (m + m), (-1 : ZMod 3) ^ i = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show m + 1 + (m + 1) = m + m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, pow_succ]; ring
  rw [this, zero_add, ← two_mul, pow_mul]; simp

theorem col_oneR (n : ℕ) : (col (oneR (ZMod 3)) : Fin (n + 1) → ZMod 3) = 1 := by
  ext k; exact oneR_succ _

/-- Constant colourings can be added in every argument of `Q`. -/
theorem QQ_shift {w : BraidWord (n + 1)} {a : Fin 4 → ℕ → ZMod 3} (h : ∀ j, after w (a j) = a j)
    (r : Fin 4 → ZMod 3) (h' : ∀ j, after w (fun k => a j k + r j * oneR (ZMod 3) k) =
      fun k => a j k + r j * oneR (ZMod 3) k) :
    QQ w (fun k => a 0 k + r 0 * oneR (ZMod 3) k) (fun k => a 1 k + r 1 * oneR (ZMod 3) k)
      (fun k => a 2 k + r 2 * oneR (ZMod 3) k) (fun k => a 3 k + r 3 * oneR (ZMod 3) k) =
      QQ w (a 0) (a 1) (a 2) (a 3) := by
  have h4 : ∀ {x y z b : ℕ → ZMod 3} (s : ZMod 3), after w x = x → after w y = y → after w z = z →
      QQ w x y z (fun k => b k + s * oneR (ZMod 3) k) = QQ w x y z b := by
    intro x y z b s hx hy hz
    rw [QQ_add_right, QQ_one w hx hy hz, mul_zero, add_zero]
  have h3 : ∀ {x y z b : ℕ → ZMod 3} (s : ZMod 3), after w x = x → after w y = y → after w z = z →
      QQ w x y (fun k => b k + s * oneR (ZMod 3) k) z = QQ w x y b z := by
    intro x y z b s hx hy hz
    rw [QQ_swap_right, h4 s hx hy hz, ← QQ_swap_right]
  rw [h4 _ (h' 0) (h' 1) (h' 2), h3 _ (h' 0) (h' 1) (h 3), QQ_symm w (h' 0) (h' 1) (h 2) (h 3),
    h4 _ (h 2) (h 3) (h' 0), h3 _ (h 2) (h 3) (h 1), QQ_symm w (h 2) (h 3) (h 0) (h 1)]

/-- A basis of the paper gives a basis with first colours `0` and the same value of `Q`. -/
theorem PaperBasis.toBas (hn : Even n) {w : BraidWord (n + 1)} (hf : fx w.toBraid = 5)
    {k : Fin 4 → Fin (n + 1) → ZMod 3} (hk : PaperBasis w k) :
    ∃ a : Fin 4 → ℕ → ZMod 3, Bas w a ∧ QQ w (a 0) (a 1) (a 2) (a 3) = lamP w k := by
  let r : Fin 4 → ZMod 3 := fun j => -k j 0
  let a : Fin 4 → ℕ → ZMod 3 := fun j l => reg (k j) l + r j * oneR (ZMod 3) l
  have hcol : ∀ j, (col (a j) : Fin (n + 1) → ZMod 3) = k j + r j • 1 := by
    intro j
    rw [← col_oneR n]
    ext i
    have h1 := congrFun (col_reg (k j)) i
    simp only [col] at h1
    simp only [col, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h1
  have hreg : ∀ j, after w (reg (k j)) = reg (k j) := fun j =>
    after_of_fixed w _ (by rw [col_reg]; exact hk.fixed j)
  have hfixa : ∀ j, after w (a j) = a j := by
    intro j
    refine after_of_fixed w _ ?_
    have h1 : toR (ZMod 3) (burauInt w) *ᵥ (1 : Fin (n + 1) → ZMod 3) = 1 := by
      have := col_burau (R := ZMod 3) w (oneR (ZMod 3))
      rwa [after_oneR, col_oneR] at this
    have h2 : toR (ZMod 3) (burauInt w) *ᵥ k j = k j := hk.fixed j
    rw [hcol, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2]
  have hz : ∀ j, a j 0 = 0 := fun j => by simp [a, reg, oneR]
  have ho : ∀ j, a j 1 = 0 := fun j => by
    have h1 : oneR (ZMod 3) 1 = 1 := rfl
    have h2 : reg (k j) 1 = k j 0 := by
      change (if h : 0 < n + 1 then k j ⟨0, h⟩ else 0) - 0 = _
      rw [dite_eq_left (Nat.succ_pos n), sub_zero]; rfl
    simp only [a, h1, h2, r]; ring
  refine ⟨a, Bas.of_indep hf ⟨hz, ho, hfixa⟩ ?_, ?_⟩
  · simp only [hcol]
    rw [Fintype.linearIndependent_iff]
    intro x hx
    -- the alternating sum shows that the constant part is zero
    set s := ∑ j, x j * r j with hs
    have h1 : ∀ i, ∑ j, x j * k j i = -s := by
      intro i
      have h2 := congrFun hx i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.one_apply, mul_one,
        mul_add, Finset.sum_add_distrib, Pi.zero_apply] at h2
      linear_combination h2
    have h3 : s = 0 := by
      have h4 : ∑ i : Fin (n + 1), (-1 : ZMod 3) ^ (i : ℕ) * ∑ j, x j * k j i = 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h5 := hk.alt j
        calc ∑ i : Fin (n + 1), (-1 : ZMod 3) ^ (i : ℕ) * (x j * k j i) =
              x j * ∑ i : Fin (n + 1), (-1 : ZMod 3) ^ (i : ℕ) * k j i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [h5, mul_zero]
      simp only [h1] at h4
      rw [← Finset.sum_mul, alt_one hn, one_mul] at h4
      exact neg_eq_zero.1 h4
    refine Fintype.linearIndependent_iff.1 hk.indep x (funext fun i => ?_)
    have := h1 i
    rw [h3, neg_zero] at this
    simpa using this
  · rw [lamP_eq]
    exact QQ_shift (a := fun j => reg (k j)) hreg r hfixa

/-- For `d = 4` and an odd number of strands a basis as in the paper exists. -/
theorem exists_paperBasis (hn : Even n) (w : BraidWord (n + 1)) (hf : fx w.toBraid = 5) :
    ∃ k, PaperBasis w k := by
  obtain ⟨a, ha⟩ := exists_basis w hf
  let s : Fin 4 → ZMod 3 := fun j => ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * col (a j) i
  refine ⟨fun j => col (a j) - s j • 1, fun j => ?_, fun j => ?_, ?_⟩
  · have h1 : toR (ZMod 3) (burauInt w) *ᵥ (1 : Fin (n + 1) → ZMod 3) = 1 := by
      have := col_burau (R := ZMod 3) w (oneR (ZMod 3))
      rwa [after_oneR, col_oneR] at this
    have h2 := col_burau w (a j)
    rw [ha.fix.fixed] at h2
    rw [b3_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2]
  · simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_sub,
      Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, alt_one hn, one_mul, sub_self]
  · rw [Fintype.linearIndependent_iff]
    intro x hx
    have h1 : ∀ i : Fin (n + 1), ∑ j, x j * col (a j) i = ∑ j, x j * s j := by
      intro i
      have h2 := congrFun hx i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.one_apply, mul_one,
        mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h2
      exact sub_eq_zero.1 h2
    have h3 : ∑ j, x j * s j = 0 := by
      rw [← h1 0]
      exact Finset.sum_eq_zero fun j _ => by simp [col, ha.fix.zero, ha.fix.one]
    obtain ⟨P, hP⟩ := ha.inv
    have h4 : YY n a *ᵥ x = 0 := by
      ext i
      have := h1 i
      rw [h3] at this
      rw [Pi.zero_apply, ← this]
      change ∑ j, col (a j) i * x j = _
      exact Finset.sum_congr rfl fun j _ => mul_comm (col (a j) i) (x j)
    have h5 := congrArg (P *ᵥ ·) h4
    simp only [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, Matrix.mulVec_zero] at h5
    exact congrFun h5

/-! ### An even number of strands -/

/-- Closures with the same Jones polynomial have the same number `d`. -/
theorem fx_of_jones {n' : ℕ} {w : BraidWord (n + 1)} {w' : BraidWord (n' + 1)}
    (h : w'.closure.jonesPolynomial = w.closure.jonesPolynomial) : fx w'.toBraid = fx w.toBraid := by
  have h1 := normSq_jones special_aSix n w
  have h2 := normSq_jones special_aSix n' w'
  rw [h, h1, card_fix, card_fix] at h2
  have h3 : 3 ^ fx w.toBraid = 3 ^ fx w'.toBraid := by exact_mod_cast h2
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3).symm

/-- One strand more, with the same closure. -/
def stab (w : BraidWord (n + 1)) : BraidWord (n + 2) := 
  w.strandIncl ++ ([(Fin.last n, 1)] : BraidWord (n + 2))

theorem jones_stab (w : BraidWord (n + 1)) :
    (stab w).closure.jonesPolynomial = w.closure.jonesPolynomial := by
  have h := jones_mul_of_trace w (stab w) 1 (by
    have h1 : BraidWord.toBraid (stab w) =
        BraidGroup.strandIncl w.toBraid * BraidGroup.sigma (n := n + 2) (Fin.last n) := by
      rw [stab, BraidWord.toBraid_append, BraidWord.toBraid_strandIncl, BraidWord.toBraid_cons,
        BraidWord.toBraid_nil]
      simp
    rw [h1, map_one, one_mul]
    exact MarkovBraid.jonesTrace_stabilize _ _)
  rwa [one_mul] at h

/-! ### The theorem -/

theorem neg_sq_values : ∀ l : ZMod 3, -l ^ 2 = 0 ∨ -l ^ 2 = -1 := by decide

theorem neg_one_ne : (-1 : ZMod 3) ≠ 1 := by decide

section

variable (H : Type*) [AddCommGroup H] [Module.Finite ℤ H]

/-- **Theorem 1.8 with the explicit `λ`**, for the closure of a braid word on an odd number `n + 1` of
strands with `d = 4`: `ρ = -λ²`, where `λ` is the sum (44) for any basis as in the paper. -/
theorem theorem_P_explicit (hn : Even n) (w : BraidWord (n + 1))
    (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) (hd : d3 H = 4) (k : Fin 4 → Fin (n + 1) → ZMod 3)
    (hk : PaperBasis w k) {f : ℤ⟦X⟧} (hf : IsSeries w.closure.jonesPolynomial f) :
    rhoRes f = -lamP w k ^ 2 := by
  have h5 : fx w.toBraid = 5 := by rw [fx_eq H w e, hd]
  obtain ⟨a, ha, hQ⟩ := hk.toBas hn h5
  rw [← hQ]; exact rhoRes_eq hn w h5 ha hf

theorem residue_exists (w : BraidWord (n + 1)) (h5 : fx w.toBraid = 5) {f : ℤ⟦X⟧}
    (hf : IsSeries w.closure.jonesPolynomial f) :
    (3 : ℤ) ∣ coeff 2 f ∧ alpha f ≠ 0 ∧ ∃ l : ZMod 3, rhoRes f = -l ^ 2 := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨a, ha⟩ := exists_basis w h5
    obtain ⟨h1, h2, -⟩ := residue_core hn w h5 ha hf
    exact ⟨h1, h2, _, rhoRes_eq hn w h5 ha hf⟩
  · have h5' : fx (stab w).toBraid = 5 := by rw [fx_of_jones (jones_stab w), h5]
    have hf' : IsSeries (stab w).closure.jonesPolynomial f := by rwa [jones_stab]
    obtain ⟨a, ha⟩ := exists_basis (stab w) h5'
    obtain ⟨h1, h2, -⟩ := residue_core hn.add_one (stab w) h5' ha hf'
    exact ⟨h1, h2, _, rhoRes_eq hn.add_one (stab w) h5' ha hf'⟩

/-- **Theorem 1.8 for closures of braid words** on any number of strands. Let `d = 4` and let
`V = s ^ a (c₀ + c₁ x + c₂ x² + ⋯)`. Then `3 ∣ c₂`, the denominator `c₄ - c₂ / 3` of `ρ` is not `0` modulo `3`,
`ρ = -λ²` for an element `λ` of `𝔽₃`, `ρ` is `0` or `-1` and never `1`, and exactly one of the conditions
`9 ∣ c₂` and `3 ∣ c₄` holds. -/
theorem theorem_P (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) (hd : d3 H = 4)
    {f : ℤ⟦X⟧} (hf : IsSeries w.closure.jonesPolynomial f) :
    (3 : ℤ) ∣ coeff 2 f ∧ alpha f ≠ 0 ∧ (∃ l : ZMod 3, rhoRes f = -l ^ 2) ∧
      (rhoRes f = 0 ∨ rhoRes f = -1) ∧ rhoRes f ≠ 1 ∧
      (((9 : ℤ) ∣ coeff 2 f ∧ ¬ (3 : ℤ) ∣ coeff 4 f) ∨ ((3 : ℤ) ∣ coeff 4 f ∧ ¬ (9 : ℤ) ∣ coeff 2 f)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : fx w.toBraid = 5 := by rw [fx_eq H w e, hd]
  obtain ⟨h1, h2, l, h3⟩ := residue_exists w h5 hf
  have h6 : rhoRes f = 0 ∨ rhoRes f = -1 := by rw [h3]; exact neg_sq_values l
  refine ⟨h1, h2, ⟨l, h3⟩, h6, ?_, ?_⟩
  · rcases h6 with h | h <;> rw [h]
    · exact zero_ne_one
    · exact neg_one_ne
  · obtain ⟨z, hz⟩ := h1
    have hdiv : coeff 2 f / 3 = z := by omega
    have k1 : alpha' f = z := by rw [alpha', hdiv]
    have k2 : alpha f = (coeff 4 f : ℤ) - z := by rw [alpha, hdiv]; push_cast; ring
    have k3 : alpha' f = rhoRes f * alpha f := by rw [rhoRes, mul_assoc, inv_mul_cancel₀ h2, mul_one]
    have k4 : (3 : ℤ) ∣ coeff 4 f ↔ ((coeff 4 f : ℤ) : ZMod 3) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
    rw [dvd_nine hz, k4, ← k1]
    rcases h6 with h | h
    · rw [h, zero_mul] at k3
      refine Or.inl ⟨k3, fun h7 => h2 ?_⟩
      rw [k2, h7, ← k1, k3, sub_zero]
    · refine Or.inr ⟨?_, fun h7 => h2 ?_⟩
      · rw [h] at k3; linear_combination k3 - k2 - k1
      · rw [h7, h] at k3; linear_combination k3

end

/-- The same theorem with the group `H` that is built from the braid word. -/
theorem theorem_P_model (w : BraidWord (n + 1)) (hd : d3 (homologyModel w) = 4) {f : ℤ⟦X⟧}
    (hf : IsSeries w.closure.jonesPolynomial f) :
    (3 : ℤ) ∣ coeff 2 f ∧ alpha f ≠ 0 ∧ (∃ l : ZMod 3, rhoRes f = -l ^ 2) ∧
      (rhoRes f = 0 ∨ rhoRes f = -1) ∧ rhoRes f ≠ 1 ∧
      (((9 : ℤ) ∣ coeff 2 f ∧ ¬ (3 : ℤ) ∣ coeff 4 f) ∨ ((3 : ℤ) ∣ coeff 4 f ∧ ¬ (9 : ℤ) ∣ coeff 2 f)) :=
  theorem_P _ w (homologyModelEquiv w) hd hf

/-! ### The residue is an invariant -/

/-- **`ρ` does not depend on the expansion and does not change under `3`-moves** (Proposition 14.1 of the
paper for closed braids). The braid `h` is a product of conjugates of `σ_i ^ 3` and `σ_i ^ (-3)`; for `h = 1` the
statement says that two expansions of the same polynomial give the same `ρ`. -/
theorem rho_move {w w' : BraidWord (n + 1)} {h : BraidGroup (n + 1)} (hh : h ∈ moveGroup n)
    (hw : w'.toBraid = h * w.toBraid) (hd : d3 (homologyModel w) = 4) {f f' : ℤ⟦X⟧}
    (hf : IsSeries w.closure.jonesPolynomial f) (hf' : IsSeries w'.closure.jonesPolynomial f') :
    rhoRes f' = rhoRes f := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : fx w.toBraid = 5 := by rw [fx_eq _ w (homologyModelEquiv w), hd]
  have h5' : fx w'.toBraid = 5 := by rw [hw, fx_mul_of_b3 (b3_moveGroup hh), h5]
  have hmem : ∀ {w : BraidWord (n + 1)} {f : ℤ⟦X⟧}, IsSeries w.closure.jonesPolynomial f →
      ∀ J : Ideal ℤ⟦X⟧, OT w.toBraid ∈ J.map (algebraMap ℤ⟦X⟧ BigRing) ↔ f ∈ J := by
    rintro w f ⟨m, c, k, hE, hfc⟩ J
    rw [OT_mem_iff w m c hE, ← hfc, Ideal.mul_unit_mem_iff_mem _ (isUnit_X_sub_one.pow k)]
  have htr : ∀ p q : ℤ, f' ∈ JI p q ↔ f ∈ JI p q := by
    intro p q
    rw [← hmem hf', ← hmem hf, hw]
    exact OT_move_J (JI p q) (fun _ h => Phi_mul_JI p q h) hh _ h5.ge
  -- membership in terms of `α` and `α'`
  have hval : ∀ {w : BraidWord (n + 1)} {f : ℤ⟦X⟧}, IsSeries w.closure.jonesPolynomial f →
      fx w.toBraid = 5 → ∀ p q : ℤ,
        (f ∈ JI p q ↔ (p : ZMod 3) * alpha' f + q * (alpha f + alpha' f) = 0) := by
    intro w f hf h5 p q
    have hK : f ∈ Kd 4 := (hmem hf _).1 (OT_mem_KB 4 _ h5.ge)
    obtain ⟨⟨z, hz⟩, -, -⟩ := residue_exists w h5 hf
    have hdiv : coeff 2 f / 3 = z := by omega
    have k1 : alpha' f = z := by rw [alpha', hdiv]
    have k2 : alpha f = (coeff 4 f : ℤ) - z := by rw [alpha, hdiv]; push_cast; ring
    rw [mem_JI, dvd_nine (y := p * z + q * coeff 4 f) (by rw [hz]; ring), k1, k2]
    push_cast
    rw [sub_add_cancel]
    exact ⟨fun h => h.2, fun h => ⟨hK, h⟩⟩
  obtain ⟨-, h2, -⟩ := residue_exists w h5 hf
  obtain ⟨-, h2', -⟩ := residue_exists w' h5' hf'
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (rhoRes f)
  have k3 : alpha' f = rhoRes f * alpha f := by rw [rhoRes, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have h6 := (hval hf' h5' (1 + r) (-r)).1 ((htr _ _).2 ((hval hf h5 (1 + r) (-r)).2 (by
    push_cast; rw [hr]; linear_combination k3)))
  push_cast at h6
  rw [hr] at h6
  have h7 : alpha' f' = rhoRes f * alpha f' := by linear_combination h6
  rw [rhoRes, h7, mul_assoc, mul_inv_cancel₀ h2', mul_one]

/-! ### Two examples -/

/-- The Chen link has `d = 4` and `ρ = -1`. -/
theorem rho_chen : d3 (homologyModel chen) = 4 ∧
    ∀ f : ℤ⟦X⟧, IsSeries chen.closure.jonesPolynomial f → rhoRes f = -1 := by
  have hd : d3 (homologyModel chen) = 4 := d3_of_b3 chen b3_chen
  refine ⟨hd, fun f hf => ?_⟩
  obtain ⟨-, h2, -, h6, -, -⟩ := theorem_P_model chen hd hf
  refine h6.resolve_left fun h0 => ?_
  obtain ⟨m, c, hV⟩ := exists_isExpansion chen
  have hc : IsSeries chen.closure.jonesPolynomial (c : ℤ⟦X⟧) := ⟨m, c, 0, hV, by simp⟩
  have h5 : fx chen.toBraid = 5 := by rw [fx_eq _ chen (homologyModelEquiv chen), hd]
  have hb := fun j => three_pow_ee_dvd_coeff _ chen (homologyModelEquiv chen) m c hV j
  rw [hd] at hb
  have h9 := chen_coeff_two m c hV (by simpa [ee] using hb 0) (by simpa [ee, ff] using hb 1)
    (by simpa [ee, ff] using hb 3)
  -- `ρ` does not depend on the expansion
  obtain ⟨k, hk⟩ := exists_paperBasis (by decide) chen h5
  have e1 := theorem_P_explicit _ (by decide) chen (homologyModelEquiv chen) hd k hk hf
  have e2 := theorem_P_explicit _ (by decide) chen (homologyModelEquiv chen) hd k hk hc
  obtain ⟨h1', h2', -⟩ := theorem_P_model chen hd hc
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨z, hz⟩ := h1'
  apply h9
  rw [← Polynomial.coeff_coe, dvd_nine hz]
  have h7 : alpha' (c : ℤ⟦X⟧) = 0 := by
    have : rhoRes (c : ℤ⟦X⟧) = 0 := by rw [e2, ← e1, h0]
    rw [rhoRes, mul_eq_zero] at this
    exact this.resolve_right (inv_ne_zero h2')
  rw [← h7, alpha', hz]; congr 1; omega

/-- The trivial link with five components has `d = 4` and `ρ = 0`. -/
theorem rho_trivial : d3 (homologyModel ([] : BraidWord (4 + 1))) = 4 ∧
    ∀ f : ℤ⟦X⟧, IsSeries (BraidWord.closure ([] : BraidWord (4 + 1))).jonesPolynomial f →
      rhoRes f = 0 := by
  have hd : d3 (homologyModel ([] : BraidWord (4 + 1))) = 4 :=
    d3_of_b3 _ (by rw [BraidWord.toBraid_nil]; exact b3_one)
  refine ⟨hd, fun f hf => ?_⟩
  have h5 : fx (BraidWord.toBraid ([] : BraidWord (4 + 1))) = 5 := by
    rw [fx_eq _ _ (homologyModelEquiv _), hd]
  obtain ⟨k, hk⟩ := exists_paperBasis (by decide) _ h5
  rw [theorem_P_explicit _ (by decide) _ (homologyModelEquiv _) hd k hk hf]
  simp [lamP]

end JonesFitting
