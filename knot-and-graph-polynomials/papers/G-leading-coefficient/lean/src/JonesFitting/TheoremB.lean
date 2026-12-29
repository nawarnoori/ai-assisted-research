import JonesFitting.OddSum
import JonesFitting.TheoremA

/-!
# Theorem B: the first coefficient for odd nullity

The nullity is `ν = 2 k + 1`, so `j = k + 1` in the paper. The matrix `G` of the paper, `eq:D`, is
rational. To stay in the integers, all formulas contain `d = det C` times the objects of the paper:
`greenMat` is `d G`, `gHat` is `d g`, `oddA` is `d A` and `oddT` is `d T`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory PowerSeries Module

namespace JonesFitting

variable {n ν : ℕ}

/-! ### The elements `A` and `T` of the paper -/

/-- The element `A_m` of the paper: `-(f_1 + f_2) ψ_2` for `σ_i` and `(f_1 + f_2) ψ_1` for `σ_i⁻¹`. -/
noncomputable def derA (m : BLetter n) : PairRing (n + 1) :=
  if m.s = 1 then -cPair (m.p.1 + m.q.1, m.q.2) else cPair (m.p.1 + m.q.1, m.p.2)

/-- The terms of the one-pair element that come from a contraction with `g` inside one letter. -/
noncomputable def ownA (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (m : BLetter n) :
    PairRing (n + 1) :=
  (gHat w G m.q.1 m.p.2 : PairRing (n + 1)) * cPair (m.p.1, m.q.2) +
    (gHat w G m.p.1 m.q.2 : PairRing (n + 1)) * cPair (m.q.1, m.p.2) -
    (gHat w G m.p.1 m.p.2 : PairRing (n + 1)) * cPair (m.q.1, m.q.2) -
    (gHat w G m.q.1 m.q.2 : PairRing (n + 1)) * cPair (m.p.1, m.p.2)

/-- `d` times the element `A` of the paper, `eq:A`. -/
noncomputable def oddA (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) :
    PairRing (n + 1) :=
  (d : PairRing (n + 1)) * (-(∑ k : Fin (n + 1), cPair (Pi.single k 1, Pi.single k 1)) +
      ((letters w).map derA).sum) +
    ((letters w).map fun m => (m.s : PairRing (n + 1)) * ownA w G m).sum

/-- The two pairs `f_1 ψ_1` and `f_2 ψ_2` of a letter, numbered by `Fin 2`. -/
def Letter.pr {V W : Type*} (m : Letter V W) : Fin 2 → V × W := ![m.p, m.q]

/-- `d` times the summand of the element `T` for two letters; `b` says if `m` stands before `m'`. The
number in front is `d Γ`. -/
noncomputable def pairT (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (b : Prop) [Decidable b] (m m' : BLetter n) : PairRing (n + 1) :=
  ∑ α : Fin 2, ∑ γ : Fin 2,
    (((if b then d * ((m.pr α).2 ⬝ᵥ (m'.pr γ).1) else 0) + gHat w G (m'.pr γ).1 (m.pr α).2 : ℤ) :
      PairRing (n + 1)) * cPair ((m.pr α).1, (m'.pr γ).2) * cPair (m.pr (1 - α)) *
      cPair (m'.pr (1 - γ))

/-- `d` times the element `T` of the paper, `eq:T` and `eq:Gamma`. -/
noncomputable def oddT (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) :
    PairRing (n + 1) :=
  ∑ a : Fin (letters w).length, ∑ b : Fin (letters w).length,
    (((letters w).get a).s : PairRing (n + 1)) * (((letters w).get b).s : PairRing (n + 1)) *
      pairT w G d (a < b) ((letters w).get a) ((letters w).get b)

/-- `greenMat` is `det C` times the matrix `G` of the paper, `eq:D`. -/
theorem greenMat_rat {r : Type} [Fintype r] [DecidableEq r] (U V : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n ≃ r ⊕ Fin ν) (C : Matrix r r ℤ) (hC : C.det ≠ 0) :
    (greenMat U V e C).map (Int.cast : ℤ → ℚ) = (C.det : ℚ) • (V.map (Int.cast : ℤ → ℚ) *
      (fromBlocks (C.map (Int.cast : ℤ → ℚ))⁻¹ 0 0 0 : Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℚ).submatrix e e *
        U.map (Int.cast : ℤ → ℚ)) := by
  have hC' : (C.det : ℚ) ≠ 0 := by exact_mod_cast hC
  have h1 : (C.map (Int.cast : ℤ → ℚ)).det = (C.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) C).symm
  have h2 : (C.adjugate).map (Int.cast : ℤ → ℚ) = (C.det : ℚ) • (C.map (Int.cast : ℤ → ℚ))⁻¹ := by
    rw [Matrix.inv_def, h1, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hC', one_smul]
    exact RingHom.map_adjugate (Int.castRingHom ℚ) C
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) =
      A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := fun A B =>
    map_mul (Int.castRingHom ℚ).mapMatrix A B
  have h3 : ((fromBlocks C.adjugate 0 0 0 : Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℤ).submatrix e e).map
      (Int.cast : ℤ → ℚ) = (C.det : ℚ) • (fromBlocks (C.map (Int.cast : ℤ → ℚ))⁻¹ 0 0 0 :
        Matrix (r ⊕ Fin ν) (r ⊕ Fin ν) ℚ).submatrix e e := by
    ext a b
    rw [map_apply, submatrix_apply, Matrix.smul_apply, submatrix_apply]
    rcases e a with i | i <;> rcases e b with k | k
    · exact congrFun (congrFun h2 i) k
    all_goals simp
  rw [greenMat, hm, hm, h3, Matrix.mul_smul, Matrix.smul_mul]

/-! ### Comparison with the elements of `SS_R` -/

theorem cPair_add_left (f f' ψ : Fin (n + 1) → ℤ) : cPair (f + f', ψ) = cPair (f, ψ) + cPair (f', ψ) := by
  apply PairRing.val_injective
  rw [map_add, val_cPair, val_cPair, val_cPair]
  have : ((f + f', 0) : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)) = (f, 0) + (f', 0) := by simp
  simp only [pairElt, this, map_add, add_mul]

theorem cPair_sub_right (f ψ ψ' : Fin (n + 1) → ℤ) : cPair (f, ψ - ψ') = cPair (f, ψ) - cPair (f, ψ') := by
  apply PairRing.val_injective
  rw [map_sub, val_cPair, val_cPair, val_cPair]
  have : ((0, ψ - ψ') : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)) = (0, ψ) - (0, ψ') := by simp
  simp only [pairElt, this, map_sub, mul_sub]

theorem letters_spec (w : BraidWord (n + 1)) :
    ∀ m ∈ letters w, (m.s = 1 ∨ m.s = -1) ∧ m.p.2 ⬝ᵥ m.q.1 = 0 := by
  induction w with
  | nil => simp [letters]
  | cons l w ih =>
    intro m hm
    rw [letters, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨m, hm, rfl⟩
    · refine ⟨?_, ?_⟩
      · rcases Int.units_eq_one_or l.2 with h | h <;> simp [firstLetter, h]
      · simp [firstLetter, (BraidGroup.strand_ne_strandSucc l.1)]
    · refine ⟨(ih m hm).1, ?_⟩
      change (m.p.2 ᵥ* letterInv l) ⬝ᵥ (letterMat l *ᵥ m.q.1) = 0
      rw [dotProduct_mulVec, vecMul_vecMul, letterInv_mul, vecMul_one]
      exact (ih m hm).2

section compare

variable (w : BraidWord (n + 1)) (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)

theorem own_eq (m : BLetter n) (h : (m.s = 1 ∨ m.s = -1) ∧ m.p.2 ⬝ᵥ m.q.1 = 0) :
    -((m.s : PairRing (n + 1)) * ownP cPair (w₀ w G) (w₁ w G d) (d : PairRing (n + 1)) m) +
        (d : PairRing (n + 1)) * cPair (derPair m) =
      (d : PairRing (n + 1)) * derA m + (m.s : PairRing (n + 1)) * ownA w G m := by
  obtain ⟨hs, h0⟩ := h
  have h1 : w₁ w G d m.p m.q = ((gHat w G m.q.1 m.p.2 : ℤ) : PairRing (n + 1)) := by
    rw [w₁, h0, mul_zero, zero_add]
  simp only [ownP, RP, HP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h1, w₀, mixP,
    ownA, derA, derPair]
  rcases hs with hs | hs
  · simp only [hs, ite_true, cPair_add_left, cPair_sub_right]
    push_cast; ring
  · have : ¬((-1 : ℤ) = 1) := by decide
    simp only [hs, this, ite_false, cPair_add_left, cPair_sub_right]
    push_cast; ring

theorem oddA_eq : oddA w G d = A₁ cPair (w₀ w G) (w₁ w G d) (d : PairRing (n + 1)) (letters w) -
    (d : PairRing (n + 1)) * (∑ k : Fin (n + 1), cPair (Pi.single k 1, Pi.single k 1) -
      ((letters w).map fun m => cPair (derPair m)).sum) := by
  have key : ∀ Λ : List (BLetter n), (∀ m ∈ Λ, (m.s = 1 ∨ m.s = -1) ∧ m.p.2 ⬝ᵥ m.q.1 = 0) →
      (d : PairRing (n + 1)) * (Λ.map derA).sum +
          (Λ.map fun m => (m.s : PairRing (n + 1)) * ownA w G m).sum =
        A₁ cPair (w₀ w G) (w₁ w G d) (d : PairRing (n + 1)) Λ +
          (d : PairRing (n + 1)) * (Λ.map fun m => cPair (derPair m)).sum := by
    intro Λ hΛ
    induction Λ with
    | nil => simp [A₁]
    | cons m Λ ih =>
      have h1 := ih fun x hx => hΛ x (by simp [hx])
      have h2 := own_eq w G d m (hΛ m (by simp))
      simp only [A₁, List.map_cons, List.sum_cons] at h1 ⊢
      linear_combination h1 - h2
  rw [oddA]
  linear_combination key _ (letters_spec w)

theorem pairT_true_add (m m' : BLetter n) :
    crossP cPair (w₀ w G) (w₁ w G d) m m' = pairT w G d True m m' + pairT w G d False m' m := by
  simp only [crossP, pairT, Fin.sum_univ_two, Letter.pr, w₀, w₁, mixP, ite_true, ite_false, zero_add]
  simp
  ring

theorem pairT_self (m : BLetter n) : pairT w G d False m m = 0 := by
  have h1 := cPair_same m.p.1 m.p.2 m.p.2
  have h2 := cPair_same m.q.1 m.q.2 m.q.2
  have h3 := cPair_same m.p.1 m.q.2 m.p.2
  have h4 := cPair_same m.q.1 m.p.2 m.q.2
  simp only [pairT, Fin.sum_univ_two, Letter.pr, ite_false, zero_add]
  simp
  linear_combination ((gHat w G m.p.1 m.p.2 : ℤ) : PairRing (n + 1)) * cPair (m.p.1, m.p.2) * h2 +
    ((gHat w G m.q.1 m.p.2 : ℤ) : PairRing (n + 1)) * cPair (m.q.1, m.q.2) * h3 +
    ((gHat w G m.p.1 m.q.2 : ℤ) : PairRing (n + 1)) * cPair (m.p.1, m.p.2) * h4 +
    ((gHat w G m.q.1 m.q.2 : ℤ) : PairRing (n + 1)) * cPair (m.q.1, m.q.2) * h1

theorem pairT_congr {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b) (m m' : BLetter n) :
    pairT w G d a m m' = pairT w G d b m m' := by
  simp only [pairT, h]

theorem oddT_eq : oddT w G d = T₁ cPair (w₀ w G) (w₁ w G d) (letters w) := by
  rw [oddT]
  generalize letters w = Λ
  induction Λ with
  | nil => rfl
  | cons m Λ ih =>
    have g0 : (m :: Λ).get (0 : Fin (Λ.length + 1)) = m := rfl
    have gs : ∀ a : Fin Λ.length, (m :: Λ).get a.succ = Λ.get a := fun a => rfl
    have t00 : pairT w G d ((0 : Fin (Λ.length + 1)) < 0) m m = 0 := by
      rw [pairT_congr w G d (b := False) (by simp)]; exact pairT_self w G d m
    have t0s : ∀ a : Fin Λ.length, pairT w G d ((0 : Fin (Λ.length + 1)) < a.succ) m (Λ.get a) =
        pairT w G d True m (Λ.get a) := fun a => pairT_congr w G d (by simp) _ _
    have ts0 : ∀ a : Fin Λ.length, pairT w G d (a.succ < (0 : Fin (Λ.length + 1))) (Λ.get a) m =
        pairT w G d False (Λ.get a) m := fun a => pairT_congr w G d (by simp) _ _
    have tss : ∀ a b : Fin Λ.length, pairT w G d (a.succ < b.succ) (Λ.get a) (Λ.get b) =
        pairT w G d (a < b) (Λ.get a) (Λ.get b) := fun a b =>
      pairT_congr w G d Fin.succ_lt_succ_iff _ _
    have hl : (Λ.map fun m' => (m'.s : PairRing (n + 1)) * crossP cPair (w₀ w G) (w₁ w G d) m m').sum =
        ∑ a : Fin Λ.length, ((Λ.get a).s : PairRing (n + 1)) *
          (pairT w G d True m (Λ.get a) + pairT w G d False (Λ.get a) m) := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i _ _ => by simp [pairT_true_add]
    rw [T₁, ← ih, hl]
    change (∑ a : Fin (Λ.length + 1), ∑ b : Fin (Λ.length + 1), _) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := Λ.length), g0, gs, t00, t0s, ts0, tss, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    have e1 : ∀ a : Fin Λ.length, ((Λ.get a).s : PairRing (n + 1)) * (m.s : PairRing (n + 1)) *
        pairT w G d False (Λ.get a) m = (m.s : PairRing (n + 1)) * (((Λ.get a).s : PairRing (n + 1)) *
          pairT w G d False (Λ.get a) m) := fun a => by ring
    simp only [e1, mul_assoc]
    ring

end compare

/-! ### The coefficient of `closedSeries` -/

theorem SS_cTop (κ y : Fin ν → Fin (n + 1) → ℤ) (Λ : List (BLetter n)) (k : ℕ)
    (φ : List (BLetter n) → PairRing (n + 1)) :
    SS Λ k (fun S => cTop κ y (φ S)) = cTop κ y (SS Λ k φ) := by
  induction Λ generalizing k φ with
  | nil => cases k <;> simp [SS]
  | cons m Λ ih =>
    cases k with
    | zero => simp only [SS, ih]
    | succ k => simp only [SS, ih, map_add, cTop_int_mul, Int.cast_id]

/-- `EP` is the sum over the choices of `k` crossings, so `k! EP = Q ^ k`. -/
theorem val_EP (w : BraidWord (n + 1)) (k : ℕ) :
    PairRing.val (EP cPair (letters w) k) = choiceSum w k := by
  have h : EP cPair (letters w) k = SS (letters w) k fun S => ((flatL S).map cPair).prod := by
    rw [EP]; congr 1; funext S; exact (prod_flatL cPair S).symm
  rw [h, ← choices_sum w k fun L => (L.map cPair).prod, map_list_sum, List.map_map, choiceSum]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rw [map_mul, val_prod_cPair, map_intCast, zsmul_eq_mul]
  · rw [map_zero]

section split

variable {r : Type} [Fintype r] [DecidableEq r] {U V : Matrix (Fin n) (Fin n) ℤ} {k : ℕ}
  {e : Fin n ≃ r ⊕ Fin (2 * k + 1)} {C : Matrix r r ℤ}

/-- The contribution of a term with `k` chosen crossings. -/
theorem coeff_small {w : BraidWord (n + 1)} (h : IsSplit (redMat w) U V e C) (hU : IsUnit U.det)
    (hV : IsUnit V.det) {t : Term n} (hg : Good w t) (hf : FirstOrder w t) (hl : t.L.length = 2 * k) :
    U.det * V.det * coeff (k + 1) t.value = t.s * cTop (ext0 (leftVec U e)) (ext0 (rightVec V e))
      ((t.L.map cPair).prod * ((C.det : PairRing (n + 1)) *
        (∑ k : Fin (n + 1), cPair (Pi.single k 1, Pi.single k 1) -
          ((letters w).map fun m => cPair (derPair m)).sum))) := by
  have hb : ∀ q, n < q + (2 * k + 1) → minorIdeal (redMat w) q = ⊥ := fun q =>
    minorIdeal_eq_bot h hU hV
  have hn : 2 * k + 1 ≤ n := by
    have := Fintype.card_congr e; simp at this; omega
  have h1 := X_pow_dvd_det hg hb (i := 1) hn (by omega)
  rw [pow_one] at h1
  have h0 : choiceDet w t.L = 0 := by
    have h2 := PowerSeries.X_dvd_iff.1 h1
    obtain ⟨Y, J, h3, -⟩ := hf
    rwa [det_open, value_split h3, RingHom.map_det, const_toS] at h2
  obtain ⟨J, hJ, hJs, hc⟩ := coeff_one_term hf h0
  obtain ⟨m, u, -, g1, g2, -⟩ := hg
  obtain rfl : m = k := by omega
  obtain ⟨D, hD⟩ := h1
  have h2 : coeff (m + 1) t.value = t.s * coeff 1 (1 + diagonal (ratioS n) * t.Z).det := by
    have h3 : t.value = X ^ (m + 1) * (PowerSeries.C t.s * ((1 + X * u) * D)) := by
      rw [Term.value, hD, g2]; ring
    rw [h3, hD, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_C_mul,
      show (1 : ℕ) = 0 + 1 from rfl, mul_comm X D, coeff_succ_mul_X]
    simp
  rw [h2, hc]
  have h3 : ∀ L : List (Pair (n + 1)), L.length = 2 * m + 1 → U.det * V.det * choiceDet w L =
      C.det * Top (ext0 (leftVec U e)) (ext0 (rightVec V e)) (pairsElt L) := fun L =>
    choiceDet_eq w h hU L
  have h4 : U.det * V.det * (J.map (choiceDet w)).sum = C.det * Top (ext0 (leftVec U e))
      (ext0 (rightVec V e)) (pairsElt t.L * derElt w) := by
    rw [← hJs, map_list_sum, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun L' hL' => h3 L' (by rw [hJ L' hL', hl])
  have h5 : U.det * V.det * ∑ k : Fin (n + 1), choiceDet w ((Pi.single k 1, Pi.single k 1) :: t.L) =
      C.det * Top (ext0 (leftVec U e)) (ext0 (rightVec V e)) (pairsElt t.L * unitElt n) := by
    rw [unitElt, Finset.mul_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h3 _ (by simp [hl]), ← (commute_pairElt _ _).eq]
    simp [pairsElt]
  have h6 : cTop (ext0 (leftVec U e)) (ext0 (rightVec V e))
      ((t.L.map cPair).prod * ((C.det : PairRing (n + 1)) *
        (∑ k : Fin (n + 1), cPair (Pi.single k 1, Pi.single k 1) -
          ((letters w).map fun m => cPair (derPair m)).sum))) =
      C.det * Top (ext0 (leftVec U e)) (ext0 (rightVec V e))
        (pairsElt t.L * (unitElt n - derElt w)) := by
    rw [mul_left_comm, cTop_int_mul]
    congr 1
    change Top _ _ (PairRing.val _) = _
    rw [map_mul, val_prod_cPair, map_sub, map_sum, map_list_sum, List.map_map]
    rfl
  rw [h6, mul_sub (pairsElt t.L), map_sub]
  linear_combination t.s * h5 - t.s * h4

/-- **Theorem B for `closedSeries`, with the exact sign**, before the factorials are cleared. -/
theorem closedSeries_odd (w : BraidWord (n + 1)) (h : IsSplit (redMat w) U V e C)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hC : C.det ≠ 0) :
    U.det * V.det * coeff (k + 1) (closedSeries w) =
      -cTop (ext0 (leftVec U e)) (ext0 (rightVec V e))
        (EP cPair (letters w) k * oddA w (greenMat U V e C) C.det +
          EP' cPair (letters w) k * oddT w (greenMat U V e C) C.det) := by
  set κ := ext0 (leftVec U e)
  set y := ext0 (rightVec V e)
  set G := greenMat U V e C
  set E : PairRing (n + 1) := (C.det : PairRing (n + 1)) *
    (∑ k : Fin (n + 1), cPair (Pi.single k 1, Pi.single k 1) -
      ((letters w).map fun m => cPair (derPair m)).sum) with hE
  have hb : ∀ q, n < q + (2 * k + 1) → minorIdeal (redMat w) q = ⊥ := fun q =>
    minorIdeal_eq_bot h hU hV
  have hn : 2 * k + 1 ≤ n := by
    have := Fintype.card_congr e; simp at this; omega
  let R := RP cPair (w₀ w G) (w₁ w G C.det) (C.det : PairRing (n + 1))
  have h1 : U.det * V.det * coeff (k + 1) (closedSeries w) =
      ((choices w).map fun t => if t.2.length = 2 * (k + 1) then (t.1 : ℤ) * cTop κ y (R t.2) else 0).sum +
      ((choices w).map fun t => if t.2.length = 2 * k then
        (t.1 : ℤ) * cTop κ y ((t.2.map cPair).prod * E) else 0).sum := by
    rw [closedSeries, coeff_sum, ← List.sum_map_mul_left, ← List.sum_map_add, choices_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have hg := allTerms_good w t ht
    have hf := allTerms_firstOrder w t ht
    obtain ⟨m, -, -, hm, -⟩ := id hg
    simp only [Function.comp_apply]
    by_cases h1 : t.L.length = 2 * (k + 1)
    · have h2 : ¬ t.L.length = 2 * k := by omega
      rw [ite_eq_left h1, ite_eq_right h2, add_zero, coeff_value hg h1]
      have h3 := choiceDet_succ w h hU hC t.L (by omega)
      linear_combination t.s * h3
    · by_cases h2 : t.L.length = 2 * k
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        exact coeff_small h hU hV hg hf h2
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        by_cases hmi : k + 1 < m
        · rw [Term.value, coeff_lt_of_dvd ((X_pow_dvd_value hg hm).mul_right _) hmi, mul_zero]
        · have h3 := mul_dvd_mul (X_pow_dvd_value hg hm)
            (X_pow_dvd_det hg hb (i := 2 * k + 1 - 2 * m) hn (by omega))
          rw [← pow_add] at h3
          rw [Term.value, coeff_lt_of_dvd h3 (by omega), mul_zero]
  have h2 := choices_sum (K := ℤ) w (k + 1) fun L => cTop κ y (R L)
  have h3 := choices_sum (K := ℤ) w k fun L => cTop κ y ((L.map cPair).prod * E)
  simp only [Int.cast_id] at h2 h3
  rw [h1, h2, h3, SS_cTop, SS_cTop, SS_R cPair _ _ _ cPair_same]
  have h4 : (SS (letters w) k fun S => ((flatL S).map cPair).prod * E) =
      E * EP cPair (letters w) k := by
    rw [EP, ← SS_mul]; congr 1; funext S; rw [prod_flatL, mul_comm]
  rw [h4, ← map_add, ← map_neg, oddA_eq, ← oddT_eq, ← hE, EP'_succ, Nat.add_sub_cancel]
  congr 1
  ring

/-- Theorem B for `closedSeries`, with the powers of `Q` and the exact sign:
`k! c_{k+1} = - Top (Q ^ k · dA + k Q ^ (k-1) · dT)` up to `det U · det V`. -/
theorem closedSeries_odd_pow (w : BraidWord (n + 1)) (h : IsSplit (redMat w) U V e C)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hC : C.det ≠ 0) :
    U.det * V.det * (k.factorial * coeff (k + 1) (closedSeries w)) =
      -Top (ext0 (leftVec U e)) (ext0 (rightVec V e))
        (tensorQ w ^ k * (oddA w (greenMat U V e C) C.det).val +
          k • (tensorQ w ^ (k - 1) * (oddT w (greenMat U V e C) C.det).val)) := by
  have h1 : k.factorial • PairRing.val (EP cPair (letters w) k * oddA w (greenMat U V e C) C.det +
      EP' cPair (letters w) k * oddT w (greenMat U V e C) C.det) = tensorQ w ^ k * (oddA w (greenMat U V e C) C.det).val +
          k • (tensorQ w ^ (k - 1) * (oddT w (greenMat U V e C) C.det).val) := by
    rw [map_add, map_mul, map_mul, smul_add, tensorQ_pow, tensorQ_pow, val_EP, smul_mul_assoc]
    congr 1
    cases k with
    | zero => rw [EP'_zero]; simp
    | succ k =>
      rw [EP'_succ, val_EP, Nat.add_sub_cancel, smul_mul_assoc, smul_smul, Nat.factorial_succ]
  rw [mul_left_comm, closedSeries_odd w h hU hV hC, ← h1, map_nsmul, nsmul_eq_mul, mul_neg]
  rfl

end split

/-! ### Theorem B -/

/-- **Theorem B of the paper** for an explicit splitting `U N V = diag(C, 0)`, for every closed braid
and every odd nullity `2 k + 1` (up to sign). -/
theorem theoremB_split {r : Type} [Fintype r] [DecidableEq r] (w : BraidWord (n + 1)) {k : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℤ} {e : Fin n ≃ r ⊕ Fin (2 * k + 1)} {C : Matrix r r ℤ}
    (h : IsSplit (redMat w) U V e C) (hU : IsUnit U.det) (hV' : IsUnit V.det) (hC : C.det ≠ 0) (m : ℤ)
    (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    (∀ i < k + 1, c.coeff i = 0) ∧ ∃ ε : ℤˣ, (k.factorial : ℤ) * c.coeff (k + 1) =
      ε * Top (ext0 (leftVec U e)) (ext0 (rightVec V e))
        (tensorQ w ^ k * (oddA w (greenMat U V e C) C.det).val +
          k • (tensorQ w ^ (k - 1) * (oddT w (greenMat U V e C) C.det).val)) := by
  have hb : ∀ q, n < q + (2 * k + 1) → minorIdeal (redMat w) q = ⊥ := fun q =>
    minorIdeal_eq_bot h hU hV'
  have hn : 2 * k + 1 ≤ n := by
    have := Fintype.card_congr e; simp at this; omega
  obtain ⟨h6, h7⟩ := coeff_compare w m c hV (k + 1) fun i hi =>
    coeff_closedSeries_eq_zero w hn hb (by omega)
  refine ⟨h6, ?_⟩
  have h8 := congrArg Int.natAbs (closedSeries_odd_pow w h hU hV' hC)
  simp only [Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hU, Int.isUnit_iff_natAbs_eq.1 hV', one_mul,
    ← h7, Int.natAbs_neg] at h8
  rw [← Int.natAbs_mul] at h8
  rcases Int.natAbs_eq_natAbs_iff.1 h8 with h | h
  · exact ⟨1, by rw [h]; simp⟩
  · exact ⟨-1, by rw [h]; simp⟩

/-- **Theorem B of the paper.** Let the group `H` have rank `2 k + 1`, and let `κ` and `y` be any bases
of the left and of the right kernel of `N`. Then there is a splitting `U N V = diag(C, 0)` with these
bases and with `|det C| = |Tors H|`, and the first coefficient is given by the formula of the paper. -/
theorem theoremB {H : Type*} [AddCommGroup H] (w : BraidWord (n + 1))
    (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) {k : ℕ}
    (κ : Basis (Fin (2 * k + 1)) ℤ (leftKer (redMat w)))
    (y : Basis (Fin (2 * k + 1)) ℤ (rightKer (redMat w)))
    (m : ℤ) (c : Polynomial ℤ) (hV : IsExpansion w.closure.jonesPolynomial m c) :
    (∀ i < k + 1, c.coeff i = 0) ∧
    ∃ (e' : Fin n ≃ Fin (n - (2 * k + 1)) ⊕ Fin (2 * k + 1)) (U V : Matrix (Fin n) (Fin n) ℤ)
      (C : Matrix (Fin (n - (2 * k + 1))) (Fin (n - (2 * k + 1))) ℤ) (ε : ℤˣ),
      IsSplit (redMat w) U V e' C ∧ IsUnit U.det ∧ IsUnit V.det ∧
      C.det.natAbs = Nat.card (Submodule.torsion ℤ H) ∧ C.det ≠ 0 ∧
      (k.factorial : ℤ) * c.coeff (k + 1) =
        ε * Top (ext0 fun i => (κ i : Fin n → ℤ)) (ext0 fun i => (y i : Fin n → ℤ))
          (tensorQ w ^ k * (oddA w (greenMat U V e' C) C.det).val +
            k • (tensorQ w ^ (k - 1) * (oddT w (greenMat U V e' C) C.det).val)) := by
  obtain ⟨e', U, V, C, hs, hU, hV', h1, h2, h3⟩ := exists_split (redMat w) κ y
  have hC := det_ne_zero_of_split hs hU hV' y h2
  obtain ⟨h4, ε, h5⟩ := theoremB_split w hs hU hV' hC m c hV
  rw [funext h1, funext h2] at h5
  exact ⟨h4, e', U, V, C, ε, hs, hU, hV', by rw [h3, card_torsion_H w e], hC, h5⟩

end JonesFitting
