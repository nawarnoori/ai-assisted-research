import PaperB.Orient
import PaperB.Twist

/-!
# The writhe of the diagrams `K(n, β)`

Four strands can be divided into two pairs in three ways. A braid word permutes these three divisions
and adds up signs. This gives a homomorphism `pairHom` that sends `σ₁` and `σ₃` to the same element.
Hence a braid in the normal closure `N` of `σ₁ σ₃⁻¹` contributes 0 to the writhe, if two strands go
up and two go down.
-/

open TauCeti TauCeti.BraidGroup

namespace PaperB

/-- The subgroup `N` of the paper: the normal closure of `σ₁ σ₃⁻¹`. -/
def N : Subgroup (BraidGroup 4) := Subgroup.normalClosure {sigma 0 * (sigma 2)⁻¹}

theorem N_le_ker {G : Type*} [Group G] (f : BraidGroup 4 →* G)
    (h : f (sigma 0) = f (sigma 2)) : N ≤ f.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ rfl
  change f _ = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-- A braid in `N` has exponent sum zero. So the factor `A ^ (-ε(β))` in the paper is 1 on `N`. -/
theorem exponentSum_of_mem {g : BraidGroup 4} (hg : g ∈ N) :
    ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1)) g = 1 :=
  N_le_ker (ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1)))
    (by rw [exponentSum_sigma, exponentSum_sigma]) hg

/-- How a letter moves the divisions into two pairs. The numbers 0, 1, 2 stand for the divisions
`12|34`, `13|24`, `14|23`. -/
def pairPerm (i : Fin (4 - 1)) : Equiv.Perm (Fin 3) :=
  ![Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 1 2] i

/-- The sign that a letter `σ_i` contributes if equal directions are given by a division. -/
def pairSign (i : Fin (4 - 1)) : Fin 3 → ℤ := ![![1, -1, -1], ![-1, -1, 1], ![1, -1, -1]] i

theorem pairSign_perm (i : Fin (4 - 1)) (k : Fin 3) :
    pairSign i (pairPerm i k) = pairSign i k := by
  revert i k; decide

/-- The step of a letter `σ_i`: move the division and add the sign. -/
def pairStep (i : Fin (4 - 1)) : Equiv.Perm (Fin 3 × ℤ) where
  toFun x := (pairPerm i x.1, x.2 + pairSign i x.1)
  invFun x := (pairPerm i x.1, x.2 - pairSign i x.1)
  left_inv x := by
    have h : pairPerm i (pairPerm i x.1) = x.1 := by generalize x.1 = k; revert i k; decide
    ext <;> simp [h, pairSign_perm]
  right_inv x := by
    have h : pairPerm i (pairPerm i x.1) = x.1 := by generalize x.1 = k; revert i k; decide
    ext <;> simp [h, pairSign_perm]

/-- The homomorphism that records divisions and signs. Its inverse reads a word from left to right. -/
noncomputable def pairHom : BraidGroup 4 →* Equiv.Perm (Fin 3 × ℤ) :=
  lift (fun i => (pairStep i)⁻¹)
    (by
      intro i j h
      have : pairStep i = pairStep j := by
        fin_cases i <;> fin_cases j <;> simp at h <;> rfl
      rw [this])
    (by
      intro i j h
      rw [← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, inv_inj]
      ext ⟨k, z⟩ : 1
      have h1 : pairPerm i (pairPerm j (pairPerm i k)) = pairPerm j (pairPerm i (pairPerm j k)) ∧
          pairSign i k + pairSign j (pairPerm i k) + pairSign i (pairPerm j (pairPerm i k)) =
          pairSign j k + pairSign i (pairPerm j k) + pairSign j (pairPerm i (pairPerm j k)) := by
        revert i j k; decide
      refine Prod.ext h1.1 ?_
      change z + pairSign i k + pairSign j (pairPerm i k) +
          pairSign i (pairPerm j (pairPerm i k)) =
        z + pairSign j k + pairSign i (pairPerm j k) + pairSign j (pairPerm i (pairPerm j k))
      linarith [h1.2])

theorem pairHom_sigma (i : Fin (4 - 1)) : pairHom (sigma i) = (pairStep i)⁻¹ := lift_sigma _ _ _ i

theorem pairHom_of_mem {g : BraidGroup 4} (hg : g ∈ N) : pairHom g = 1 :=
  N_le_ker pairHom (by rw [pairHom_sigma, pairHom_sigma]; rfl) hg

/-- Two of the four strands go up. -/
def Balanced (o : Fin 4 → Bool) : Prop := (Finset.univ.filter fun i => o i = true).card = 2

instance (o : Fin 4 → Bool) : Decidable (Balanced o) := by unfold Balanced; infer_instance

/-- The division of the four strands into pairs with equal directions. -/
def division (o : Fin 4 → Bool) : Fin 3 := if o 0 = o 1 then 0 else if o 0 = o 2 then 1 else 2

/-- The exchange of the strands `i` and `i + 1`, in a form that can be computed. -/
def swapFn (i : Fin (4 - 1)) (o : Fin 4 → Bool) : Fin 4 → Bool :=
  ![![o 1, o 0, o 2, o 3], ![o 0, o 2, o 1, o 3], ![o 0, o 1, o 3, o 2]] i

theorem comp_transposition (i : Fin (4 - 1)) (o : Fin 4 → Bool) :
    o ∘ transposition i = swapFn i o := by
  funext p
  have h : transposition i p =
      (![![1, 0, 2, 3], ![0, 2, 1, 3], ![0, 1, 3, 2]] : Fin 3 → Fin 4 → Fin 4) i p := by
    apply Fin.ext
    rw [val_transposition_apply]
    revert i p; decide
  rw [Function.comp_apply, h]
  fin_cases i <;> fin_cases p <;> rfl

theorem sgn_step (i : Fin (4 - 1)) (ε : ℤˣ) (o : Fin 4 → Bool) (h : Balanced o) :
    Balanced (swapFn i o) ∧ division (swapFn i o) = pairPerm i (division o) ∧
      sgn ε (o (strand i)) (o (strandSucc i)) = ε * pairSign i (division o) := by
  have hs : strand i = (![0, 1, 2] : Fin 3 → Fin 4) i := by fin_cases i <;> rfl
  have hs' : strandSucc i = (![1, 2, 3] : Fin 3 → Fin 4) i := by fin_cases i <;> rfl
  have key : ∀ (i : Fin 3) (o : Fin 4 → Bool), Balanced o →
      Balanced (swapFn i o) ∧ division (swapFn i o) = pairPerm i (division o) ∧
      (if o ((![0, 1, 2] : Fin 3 → Fin 4) i) = o ((![1, 2, 3] : Fin 3 → Fin 4) i) then (1 : ℤ)
        else -1) = pairSign i (division o) := by decide
  obtain ⟨h1, h2, h3⟩ := key i o h
  refine ⟨h1, h2, ?_⟩
  rw [hs, hs', ← h3, sgn]
  split_ifs <;> simp

/-- Directions along a braid word on four strands. -/
theorem exists_path (w : BraidWord 4) : ∀ (o : Fin 4 → Bool), Balanced o → ∃ z : ℤ,
    Path (crossWord w) o (o ∘ permHom 4 w.toBraid) z ∧ ∀ z₀,
      ((pairHom w.toBraid)⁻¹ (division o, z₀)).2 = z₀ + z := by
  induction w with
  | nil =>
    intro o _
    refine ⟨0, ?_, fun z₀ => ?_⟩
    · rw [BraidWord.toBraid_nil, map_one]; exact .nil o
    · rw [BraidWord.toBraid_nil, map_one]; simp
  | cons x w ih =>
    intro o ho
    obtain ⟨i, ε⟩ := x
    obtain ⟨h1, h2, h3⟩ := sgn_step i ε o ho
    rw [← comp_transposition] at h1 h2
    obtain ⟨z, hz, hz'⟩ := ih _ h1
    refine ⟨sgn ε (o (strand i)) (o (strandSucc i)) + z, ?_, fun z₀ => ?_⟩
    · have h := Path.cross i ε o hz
      have e : permHom 4 (sigma i ^ (ε : ℤ)) = transposition i := by
        rw [map_zpow, permHom_sigma]
        rcases Int.units_eq_one_or ε with rfl | rfl
        · simp
        · rw [Units.val_neg, Units.val_one, zpow_neg_one, inv_eq_iff_mul_eq_one]
          exact transposition_mul_self i
      rw [BraidWord.toBraid_cons, map_mul, e, Equiv.Perm.coe_mul, ← Function.comp_assoc]
      exact h
    · have e : (pairHom (sigma i ^ (ε : ℤ)))⁻¹ (division o, z₀) =
          (division (o ∘ transposition i), z₀ + ε * pairSign i (division o)) := by
        rw [h2, map_zpow, pairHom_sigma]
        rcases Int.units_eq_one_or ε with rfl | rfl
        · simp [pairStep]
        · simp only [Units.val_neg, Units.val_one, zpow_neg_one, inv_inv]
          change (pairPerm i _, z₀ - _) = _
          congr 1; ring
      rw [BraidWord.toBraid_cons, map_mul, mul_inv_rev, Equiv.Perm.mul_apply, e, hz', h3]; ring

/-- The directions of the four strands in `K(n, β)`: up, down, up, down. -/
def dirs : Fin 4 → Bool := ![true, false, true, false]

theorem path_pure {w : BraidWord 4} (hN : w.toBraid ∈ N) (hp : w.toBraid ∈ pureSubgroup 4) :
    Path (crossWord w) dirs dirs 0 := by
  obtain ⟨z, h, h'⟩ := exists_path w dirs (by decide)
  have h0 := h' 0
  rw [pairHom_of_mem hN] at h0
  rw [mem_pureSubgroup.1 hp] at h
  have : z = 0 := by simpa using h0.symm
  rw [this] at h
  exact h

theorem strand4 (i : Fin (4 - 1)) : strand i = (![0, 1, 2] : Fin 3 → Fin 4) i := by
  fin_cases i <;> rfl

theorem strandSucc4 (i : Fin (4 - 1)) : strandSucc i = (![1, 2, 3] : Fin 3 → Fin 4) i := by
  fin_cases i <;> rfl

/-- The writhe of `K(n, β)`. -/
def knotWrithe (n : ℕ) : ℤ := if Even n then n - 2 else n + 2

theorem path_twists (W : TangleWord 4) (z : ℤ) (o' : Fin 4 → Bool) (n : ℕ) :
    ∀ c, Path W ![true, false, xor c (decide (Odd n)), !(xor c (decide (Odd n)))] o' z →
    Path (List.replicate n (.cross 2 (-1)) ++ W) ![true, false, c, !c] o' (n + z) := by
  induction n with
  | zero => intro c h; simpa using h
  | succ n ih =>
    intro c h
    have e : (![true, false, c, !c] : Fin 4 → Bool) ∘ transposition (2 : Fin (4 - 1)) =
        ![true, false, !c, !!c] := by
      rw [comp_transposition]; clear * -; revert c; decide
    have h1 := ih (!c) (by
      have : xor (!c) (decide (Odd n)) = xor c (decide (Odd (n + 1))) := by
        by_cases hn : Odd n <;> simp [hn, Nat.odd_add_one]
      rw [this]; exact h)
    rw [← e] at h1
    have h2 := Path.cross (2 : Fin (4 - 1)) (-1) _ h1
    have h3 : sgn (-1) ((![true, false, c, !c] : Fin 4 → Bool) (strand (2 : Fin (4 - 1))))
        ((![true, false, c, !c] : Fin 4 → Bool) (strandSucc (2 : Fin (4 - 1)))) = 1 := by
      rw [strand4, strandSucc4]; clear * -; revert c; decide
    rw [h3] at h2
    rw [List.replicate_succ, List.cons_append]
    convert h2 using 1
    push_cast; ring

theorem hook_dirs (i : Fin (4 - 1)) {W : TangleWord 4} {o' : Fin 4 → Bool} {z : ℤ}
    (h : Path W dirs o' z) : Path (.hook i :: W) dirs o' z := by
  refine .hook i dirs dirs ?_ ?_ (fun _ _ _ => rfl) h <;>
    (rw [strand4, strandSucc4]; revert i; decide)

theorem path_clasp (c : Bool) : Path [.cross 1 1, .cross 1 1, .hook 2, .hook 1, .hook 0]
    ![true, false, c, !c] dirs (if c then -2 else 2) := by
  have h0 : Path [.hook 1, .hook 0] dirs dirs 0 := hook_dirs 1 (hook_dirs 0 (.nil dirs))
  have h1 : Path [.hook 2, .hook 1, .hook 0] ![true, false, c, !c] dirs 0 := by
    refine .hook 2 _ dirs ?_ ?_ ?_ h0
    · rw [strand4, strandSucc4]; clear * -; revert c; decide
    · rw [strand4, strandSucc4]; decide
    · intro p hp hp'
      rw [strand4] at hp
      rw [strandSucc4] at hp'
      clear * - hp hp'; revert c p; decide
  have e1 : (![true, c, false, !c] : Fin 4 → Bool) ∘ transposition (1 : Fin (4 - 1)) =
      ![true, false, c, !c] := by rw [comp_transposition]; clear * -; revert c; decide
  have e2 : (![true, false, c, !c] : Fin 4 → Bool) ∘ transposition (1 : Fin (4 - 1)) =
      ![true, c, false, !c] := by rw [comp_transposition]; clear * -; revert c; decide
  rw [← e1] at h1
  have h2 := Path.cross (1 : Fin (4 - 1)) 1 _ h1
  rw [← e2] at h2
  have h3 := Path.cross (1 : Fin (4 - 1)) 1 _ h2
  rw [e2] at h3
  rw [strand4, strandSucc4] at h3
  convert h3 using 1
  clear * -; revert c; decide

/-- The strands of `K(n, β)` have directions that close up, and the signs of the crossings add up to
the number `knotWrithe n`, which does not depend on `β`. -/
theorem path_knot (n : ℕ) {w : BraidWord 4} (hN : w.toBraid ∈ N)
    (hp : w.toBraid ∈ pureSubgroup 4) : Path (knotWord n w) dirs dirs (knotWrithe n) := by
  have h1 := path_twists _ _ dirs n true (path_clasp (xor true (decide (Odd n))))
  have h2 := (path_pure hN hp).append (hook_dirs 1 (hook_dirs 0 h1))
  rw [knotWord, restWord]
  convert h2 using 1
  rw [knotWrithe]
  by_cases hn : Even n
  · have : ¬ Odd n := Nat.not_odd_iff_even.2 hn
    simp [hn, this]; ring
  · have : Odd n := Nat.not_even_iff_odd.1 hn
    simp [hn, this]

end PaperB
