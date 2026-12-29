import JonesFitting.Forms

/-!
# One common basis on both sides, for nullity 2

For an odd number of strands the paper evaluates `Q` on the lattice `K` of the colourings with
alternating sum `0`, with the same basis on both sides. This file proves this form of Theorem A for
nullity 2 (`theoremA_common`). It needs that `Q` vanishes on the vector `f_0 = (1, …, 1)` and on the
alternating form, statement (P7)(c) of the paper. Both follow from an explicit telescoping sum.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory Module

namespace JonesFitting

variable {n : ℕ}

/-- The sum of `p_a q_b` over `a < b`. -/
def ordSum {m : ℕ} (p q : Fin m → ℤ) : ℤ := ∑ b, q b * ∑ a ∈ Iio b, p a

/-- How the ordered sum changes if `p` and `q` change only at two neighbours, with the same sum. -/
theorem ordSum_change {m : ℕ} {p q p' q' : Fin m → ℤ} {i j : Fin m} (hij : (j : ℕ) = i + 1)
    (hp : ∀ a, a ≠ i → a ≠ j → p' a = p a) (hq : ∀ a, a ≠ i → a ≠ j → q' a = q a)
    (hp' : p' i + p' j = p i + p j) (hq' : q' i + q' j = q i + q j) :
    ordSum p' q' - ordSum p q = p' i * q' j - p i * q j := by
  have hne : i ≠ j := by rintro rfl; omega
  have h1 : ∀ b, b ≠ j → ∑ a ∈ Iio b, p' a = ∑ a ∈ Iio b, p a := by
    intro b hb
    rcases lt_or_ge b i with h | h
    · refine Finset.sum_congr rfl fun a ha => hp a ?_ ?_ <;>
      · have := Finset.mem_Iio.1 ha
        intro h'; subst h'; simp only [Fin.lt_def] at *; omega
    · rcases eq_or_lt_of_le h with rfl | h
      · refine Finset.sum_congr rfl fun a ha => hp a ?_ ?_ <;>
        · have := Finset.mem_Iio.1 ha
          intro h'; subst h'; simp only [Fin.lt_def] at *; omega
      · have hjb : j < b := by
          simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at *; omega
        have hi : i ∈ Iio b := Finset.mem_Iio.2 h
        have hj : j ∈ (Iio b).erase i := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_Iio.2 hjb⟩
        rw [← Finset.add_sum_erase _ p' hi, ← Finset.add_sum_erase _ p' hj,
          ← Finset.add_sum_erase _ p hi, ← Finset.add_sum_erase _ p hj, ← add_assoc, ← add_assoc, hp']
        congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        have h3 := Finset.mem_erase.1 ha
        exact hp a (Finset.mem_erase.1 h3.2).1 h3.1
  have h2 : ∀ p : Fin m → ℤ, ∑ a ∈ Iio j, p a = p i + ∑ a ∈ Iio i, p a := by
    intro p
    have : Iio j = insert i (Iio i) := by
      ext a; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    rw [this, Finset.sum_insert (by simp)]
  have hj : j ∈ (univ : Finset (Fin m)).erase i := Finset.mem_erase.2 ⟨hne.symm, mem_univ _⟩
  have h3 : ∑ b ∈ (univ.erase i).erase j, q' b * ∑ a ∈ Iio b, p' a =
      ∑ b ∈ (univ.erase i).erase j, q b * ∑ a ∈ Iio b, p a := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have h4 := Finset.mem_erase.1 hb
    rw [h1 b h4.1, hq b (Finset.mem_erase.1 h4.2).1 h4.1]
  rw [ordSum, ordSum, ← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase _ (fun b => q b * ∑ a ∈ Iio b, p a) (mem_univ i),
    ← Finset.add_sum_erase _ (fun b => q b * ∑ a ∈ Iio b, p a) hj, h3, h1 i hne, h2, h2, h1 i hne]
  linear_combination (∑ a ∈ Iio i, p a) * hq'

/-- The alternating form. -/
def altForm (m : ℕ) : Fin m → ℤ := fun k => (-1) ^ (k : ℕ)

/-! ### The action of a letter on forms and vectors -/

theorem vecMul_blk {m : ℕ} {i j : Fin m} (h : i ≠ j) (κ : Fin m → ℤ) (a b c d : ℤ) :
    (κ ᵥ* blk i j a b c d) i = κ i * a + κ j * c ∧ (κ ᵥ* blk i j a b c d) j = κ i * b + κ j * d ∧
      ∀ k, k ≠ i → k ≠ j → (κ ᵥ* blk i j a b c d) k = κ k := by
  have key : ∀ k, (κ ᵥ* blk i j a b c d) k = κ ⬝ᵥ (blk i j a b c d *ᵥ Pi.single k 1) := by
    intro k; rw [mulVec_single_one]; rfl
  have hs := blk_single h a b c d
  refine ⟨?_, ?_, fun k hi hj => ?_⟩
  · rw [key, hs.1, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single_one,
      dotProduct_single_one, smul_eq_mul, smul_eq_mul]; ring
  · rw [key, hs.2.1, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single_one,
      dotProduct_single_one, smul_eq_mul, smul_eq_mul]; ring
  · rw [key, hs.2.2 k hi hj]; simp

theorem blk_mulVec {m : ℕ} {i j : Fin m} (h : i ≠ j) (y : Fin m → ℤ) (a b c d : ℤ) :
    (blk i j a b c d *ᵥ y) i = a * y i + b * y j ∧ (blk i j a b c d *ᵥ y) j = c * y i + d * y j ∧
      ∀ k, k ≠ i → k ≠ j → (blk i j a b c d *ᵥ y) k = y k := by
  have hT : ∀ k, (blk i j a b c d *ᵥ y) k = (y ᵥ* (blk i j a b c d)ᵀ) k := fun k => by
    rw [vecMul_transpose]
  have hb : (blk i j a b c d)ᵀ = blk i j a c b d := by
    ext k l
    simp only [transpose_apply, blk, of_apply]
    rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
    · simp
    · rcases eq_or_ne l j with rfl | hl'
      · simp [h.symm]
      · simp [hl, hl', hl.symm]
    · rcases eq_or_ne l j with rfl | hl' <;> simp [*]
    · rcases eq_or_ne l i with rfl | hl1 <;> rcases eq_or_ne k j with rfl | hk1
      · simp [hk]
      · simp [hk, hk1, hl]
      · rcases eq_or_ne l k with rfl | hl2
        · simp_all
        · simp [hk, hl1, hl2, hl2.symm]
      · rcases eq_or_ne l j with rfl | hl2
        · simp [hk, hk1, hl1, hl]
        · simp [hk, hk1, hl1, hl2, hl, hl.symm]
  have hv := vecMul_blk h y a c b d
  refine ⟨?_, ?_, fun k hi hj => ?_⟩
  · rw [hT, hb, hv.1]; ring
  · rw [hT, hb, hv.2.1]; ring
  · rw [hT, hb, hv.2.2 k hi hj]

/-- What a letter does with a form and with a vector, seen from its two strands `i` and `j`. -/
theorem letter_action (l : Fin (n + 1 - 1) × ℤˣ) :
    ∃ i j : Fin (n + 1), BraidGroup.strand l.1 = i ∧ BraidGroup.strandSucc l.1 = j ∧
      (j : ℕ) = i + 1 ∧ i ≠ j ∧
      (∀ κ : Fin (n + 1) → ℤ, ∀ k, k ≠ i → k ≠ j → (κ ᵥ* letterMat l) k = κ k) ∧
      (∀ y : Fin (n + 1) → ℤ, ∀ k, k ≠ i → k ≠ j → (letterInv l *ᵥ y) k = y k) ∧
      (((l.2 : ℤ) = 1 ∧ (∀ κ : Fin (n + 1) → ℤ, (κ ᵥ* letterMat l) i = 2 * κ i + κ j ∧
          (κ ᵥ* letterMat l) j = -κ i) ∧
        ∀ y : Fin (n + 1) → ℤ, (letterInv l *ᵥ y) i = y j ∧ (letterInv l *ᵥ y) j = 2 * y j - y i) ∨
      ((l.2 : ℤ) = -1 ∧ (∀ κ : Fin (n + 1) → ℤ, (κ ᵥ* letterMat l) i = -κ j ∧
          (κ ᵥ* letterMat l) j = κ i + 2 * κ j) ∧
        ∀ y : Fin (n + 1) → ℤ, (letterInv l *ᵥ y) i = 2 * y i - y j ∧ (letterInv l *ᵥ y) j = y i)) := by
  obtain ⟨i, ε⟩ := l
  have h := BraidGroup.strand_ne_strandSucc i
  refine ⟨_, _, rfl, rfl, strandSucc_val i, h, ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [letterInv, letterMat_one, letterMat_neg_one]
    refine ⟨fun κ => (vecMul_blk h κ _ _ _ _).2.2, fun y => (blk_mulVec h y _ _ _ _).2.2,
      Or.inl ⟨rfl, fun κ => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩⟩
    · rw [(vecMul_blk h κ _ _ _ _).1]; ring
    · rw [(vecMul_blk h κ _ _ _ _).2.1]; ring
    · rw [(blk_mulVec h y _ _ _ _).1]; ring
    · rw [(blk_mulVec h y _ _ _ _).2.1]; ring
  · rw [letterInv, neg_neg, letterMat_one, letterMat_neg_one]
    refine ⟨fun κ => (vecMul_blk h κ _ _ _ _).2.2, fun y => (blk_mulVec h y _ _ _ _).2.2,
      Or.inr ⟨rfl, fun κ => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩⟩
    · rw [(vecMul_blk h κ _ _ _ _).1]; ring
    · rw [(vecMul_blk h κ _ _ _ _).2.1]; ring
    · rw [(blk_mulVec h y _ _ _ _).1]; ring
    · rw [(blk_mulVec h y _ _ _ _).2.1]; ring

theorem letterInv_ones (l : Fin (n + 1 - 1) × ℤˣ) :
    letterInv l *ᵥ (1 : Fin (n + 1) → ℤ) = 1 := by
  obtain ⟨i, j, -, -, -, -, -, h2, h3⟩ := letter_action l
  ext k
  by_cases hi : k = i
  · subst hi; rcases h3 with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [(h 1).1] <;> simp
  · by_cases hj : k = j
    · subst hj; rcases h3 with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [(h 1).2] <;> simp
    · exact h2 1 k hi hj

theorem alt_letterMat (l : Fin (n + 1 - 1) × ℤˣ) :
    altForm (n + 1) ᵥ* letterMat l = altForm (n + 1) := by
  obtain ⟨i, j, -, -, hij, -, h1, -, h3⟩ := letter_action l
  have ha : altForm (n + 1) j = -altForm (n + 1) i := by rw [altForm, altForm, hij, pow_succ]; ring
  ext k
  by_cases hi : k = i
  · subst hi; rcases h3 with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [(h _).1, ha] <;> ring
  · by_cases hj : k = j
    · subst hj; rcases h3 with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [(h _).2, ha] <;> ring
    · exact h1 _ k hi hj

/-! ### Statement (P7)(c): `Q` vanishes on `f_0` and on the alternating form -/

/-- The potential for the vector `f_0`. -/
def potOne (κ κ' y : Fin (n + 1) → ℤ) : ℤ :=
  ordSum κ (fun a => κ' a * y a) - ordSum κ' (fun a => κ a * y a)

/-- The potential for the alternating form. -/
def potAlt (κ y y' : Fin (n + 1) → ℤ) : ℤ :=
  ordSum (fun a => κ a * y a) (fun a => altForm (n + 1) a * y' a) -
    ordSum (fun a => κ a * y' a) (fun a => altForm (n + 1) a * y a)

theorem qForm_one (w : BraidWord (n + 1)) (κ κ' z : Fin (n + 1) → ℤ) :
    qForm w κ κ' (burauInt w *ᵥ z) 1 =
      potOne κ κ' (burauInt w *ᵥ z) - potOne (κ ᵥ* burauInt w) (κ' ᵥ* burauInt w) z := by
  induction w generalizing κ κ' with
  | nil =>
    have hB : burauInt ([] : List _) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := burauInt_nil
    rw [hB, one_mulVec, vecMul_one, vecMul_one]; simp [qForm]
  | cons l w ih =>
    have hB : burauInt (l :: w : List _) = letterMat l * burauInt w := burauInt_cons l w
    have hz : letterInv l *ᵥ (burauInt (l :: w : List _) *ᵥ z) = burauInt w *ᵥ z := by
      rw [hB, ← mulVec_mulVec, mulVec_mulVec _ (letterInv l), letterInv_mul, one_mulVec]
    rw [qForm, letterInv_ones, hz, ih, vecMul_vecMul, vecMul_vecMul, ← hB]
    generalize hy : burauInt (l :: w : List _) *ᵥ z = y at hz ⊢
    rw [← hz]
    obtain ⟨i, j, hi, hj, hij, -, h1, h2, h3⟩ := letter_action l
    rw [hi, hj]
    have g : ∀ κ κ' : Fin (n + 1) → ℤ, ordSum (κ ᵥ* letterMat l)
        (fun a => (κ' ᵥ* letterMat l) a * (letterInv l *ᵥ y) a) - ordSum κ (fun a => κ' a * y a) =
        (κ ᵥ* letterMat l) i * ((κ' ᵥ* letterMat l) j * (letterInv l *ᵥ y) j) -
          κ i * (κ' j * y j) := fun κ κ' => by
      refine ordSum_change hij (h1 κ) (fun a ha hb => by rw [h1 κ' a ha hb, h2 y a ha hb]) ?_ ?_ <;>
        rcases h3 with ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ <;> simp only [h4, h5] <;> ring
    have g1 := g κ κ'
    have g2 := g κ' κ
    simp only [potOne, Pi.one_apply]
    rcases h3 with ⟨hs, h4, h5⟩ | ⟨hs, h4, h5⟩ <;> rw [hs] <;>
      rw [(h4 κ).1, (h4 κ').2, (h5 y).2] at g1 <;> rw [(h4 κ').1, (h4 κ).2, (h5 y).2] at g2 <;>
      linear_combination g1 - g2

theorem qForm_alt (w : BraidWord (n + 1)) (κ z z' : Fin (n + 1) → ℤ) :
    qForm w (altForm (n + 1)) κ (burauInt w *ᵥ z) (burauInt w *ᵥ z') =
      potAlt κ (burauInt w *ᵥ z) (burauInt w *ᵥ z') - potAlt (κ ᵥ* burauInt w) z z' := by
  induction w generalizing κ with
  | nil =>
    have hB : burauInt ([] : List _) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := burauInt_nil
    rw [hB, one_mulVec, one_mulVec, vecMul_one]; simp [qForm]
  | cons l w ih =>
    have hB : burauInt (l :: w : List _) = letterMat l * burauInt w := burauInt_cons l w
    have hz : ∀ z, letterInv l *ᵥ (burauInt (l :: w : List _) *ᵥ z) = burauInt w *ᵥ z := fun z => by
      rw [hB, ← mulVec_mulVec, mulVec_mulVec _ (letterInv l), letterInv_mul, one_mulVec]
    rw [qForm, alt_letterMat, hz, hz, ih, vecMul_vecMul, ← hB]
    have hz1 := hz z
    have hz2 := hz z'
    generalize burauInt (l :: w : List _) *ᵥ z = y at hz1 ⊢
    generalize burauInt (l :: w : List _) *ᵥ z' = y' at hz2 ⊢
    rw [← hz1, ← hz2]
    obtain ⟨i, j, hi, hj, hij, -, h1, h2, h3⟩ := letter_action l
    rw [hi, hj]
    have ha : altForm (n + 1) j = -altForm (n + 1) i := by rw [altForm, altForm, hij, pow_succ]; ring
    have g : ∀ y y' : Fin (n + 1) → ℤ, ordSum (fun a => (κ ᵥ* letterMat l) a * (letterInv l *ᵥ y) a)
        (fun a => altForm (n + 1) a * (letterInv l *ᵥ y') a) -
          ordSum (fun a => κ a * y a) (fun a => altForm (n + 1) a * y' a) =
        ((κ ᵥ* letterMat l) i * (letterInv l *ᵥ y) i) * (altForm (n + 1) j * (letterInv l *ᵥ y') j) -
          (κ i * y i) * (altForm (n + 1) j * y' j) := fun y y' => by
      refine ordSum_change hij (fun a ha hb => by rw [h1 κ a ha hb, h2 y a ha hb])
        (fun a ha hb => by rw [h2 y' a ha hb]) ?_ ?_ <;>
        rcases h3 with ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ <;> simp only [h4, h5, ha] <;> ring
    have g1 := g y y'
    have g2 := g y' y
    simp only [potAlt]
    rcases h3 with ⟨hs, h4, h5⟩ | ⟨hs, h4, h5⟩ <;> rw [hs] <;>
      rw [(h4 κ).1, (h5 y).1, (h5 y').2, ha] at g1 <;>
      rw [(h4 κ).1, (h5 y').1, (h5 y).2, ha] at g2 <;> rw [ha] <;>
      linear_combination g1 - g2

/-- `Q(κ, κ'; y, f_0) = 0` for all invariant forms and all fixed vectors. -/
theorem qForm_one_eq_zero {w : BraidWord (n + 1)} {κ κ' y : Fin (n + 1) → ℤ}
    (h : κ ᵥ* burauInt w = κ) (h' : κ' ᵥ* burauInt w = κ') (hy : burauInt w *ᵥ y = y) :
    qForm w κ κ' y 1 = 0 := by
  have := qForm_one w κ κ' y
  rwa [h, h', hy, sub_self] at this

/-- `Q(alt, κ; y, y') = 0` for all invariant forms and all fixed vectors. -/
theorem qForm_alt_eq_zero {w : BraidWord (n + 1)} {κ y y' : Fin (n + 1) → ℤ}
    (h : κ ᵥ* burauInt w = κ) (hy : burauInt w *ᵥ y = y) (hy' : burauInt w *ᵥ y' = y') :
    qForm w (altForm (n + 1)) κ y y' = 0 := by
  have := qForm_alt w κ y y'
  rwa [h, hy, hy', sub_self] at this

/-! ### `qForm` is linear and alternating -/

theorem qForm_swap_left (w : BraidWord (n + 1)) (κ κ' y y' : Fin (n + 1) → ℤ) :
    qForm w κ' κ y y' = -qForm w κ κ' y y' := by
  induction w generalizing κ κ' y y' with
  | nil => simp [qForm]
  | cons l w ih => rw [qForm, qForm, ih]; ring

theorem qForm_swap_right (w : BraidWord (n + 1)) (κ κ' y y' : Fin (n + 1) → ℤ) :
    qForm w κ κ' y' y = -qForm w κ κ' y y' := by
  induction w generalizing κ κ' y y' with
  | nil => simp [qForm]
  | cons l w ih => rw [qForm, qForm, ih]; ring

theorem qForm_sub_left (w : BraidWord (n + 1)) (κ α κ' y y' : Fin (n + 1) → ℤ) (c : ℤ) :
    qForm w (κ - c • α) κ' y y' = qForm w κ κ' y y' - c * qForm w α κ' y y' := by
  induction w generalizing κ α κ' y y' with
  | nil => simp [qForm]
  | cons l w ih =>
    rw [qForm, qForm, qForm, sub_vecMul, smul_vecMul, ih]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem qForm_sub_right (w : BraidWord (n + 1)) (κ κ' y y' z : Fin (n + 1) → ℤ) (c : ℤ) :
    qForm w κ κ' y (y' - c • z) = qForm w κ κ' y y' - c * qForm w κ κ' y z := by
  induction w generalizing κ κ' y y' z with
  | nil => simp [qForm]
  | cons l w ih =>
    rw [qForm, qForm, qForm, mulVec_sub, mulVec_smul, ih]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Multiples of the alternating form and of `f_0` may be left out of the arguments of `Q`. -/
theorem qForm_normalise {w : BraidWord (n + 1)} {κ κ' y y' : Fin (n + 1) → ℤ}
    (h : κ ᵥ* burauInt w = κ) (h' : κ' ᵥ* burauInt w = κ') (hy : burauInt w *ᵥ y = y)
    (hy' : burauInt w *ᵥ y' = y') (a a' b b' : ℤ) :
    qForm w (κ - a • altForm (n + 1)) (κ' - a' • altForm (n + 1)) (y - b • (1 : Fin (n + 1) → ℤ))
      (y' - b' • (1 : Fin (n + 1) → ℤ)) = qForm w κ κ' y y' := by
  have h1 : burauInt w *ᵥ (1 : Fin (n + 1) → ℤ) = 1 := by
    have := TauCeti.KnotTheory.burau_sub_one_mulVec_one (-1 : ℤˣ) w.toBraid
    have h2 : (burauInt w - 1) *ᵥ (1 : Fin (n + 1) → ℤ) = 0 := by simpa only [burauInt] using this
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h2
  have ha : altForm (n + 1) ᵥ* burauInt w = altForm (n + 1) := by
    have h2 := alt_vecMul w
    rwa [vecMul_sub, vecMul_one, sub_eq_zero] at h2
  have s : ∀ (z z' : Fin (n + 1) → ℤ), burauInt w *ᵥ z = z → burauInt w *ᵥ z' = z' →
      qForm w (κ - a • altForm (n + 1)) (κ' - a' • altForm (n + 1)) z z' = qForm w κ κ' z z' := by
    intro z z' hz hz'
    rw [qForm_sub_left, qForm_swap_left w (κ' - _) κ, qForm_swap_left w (κ' - _) (altForm (n + 1)),
      qForm_sub_left, qForm_sub_left, qForm_alt_eq_zero h hz hz', qForm_alt_eq_zero ha hz hz',
      qForm_swap_left w (altForm (n + 1)) κ', qForm_alt_eq_zero h' hz hz', qForm_swap_left w κ κ']
    ring
  have f : ∀ (z : Fin (n + 1) → ℤ) (c : ℤ), burauInt w *ᵥ z = z →
      burauInt w *ᵥ (z - c • (1 : Fin (n + 1) → ℤ)) = z - c • 1 := fun z c hz => by
    rw [mulVec_sub, mulVec_smul, hz, h1]
  rw [s _ _ (f y b hy) (f y' b' hy'), qForm_sub_right, qForm_one_eq_zero h h' (f y b hy),
    qForm_swap_right w κ κ' y', qForm_sub_right, qForm_one_eq_zero h h' hy', qForm_swap_right w κ κ' y y']
  ring

/-! ### The symplectic form -/

/-- The form `⟨v, y⟩` of the paper, (P7): `⟨e_i + e_{i+1}, y⟩ = y_{i+1} - y_i`. -/
def pairing (v y : Fin (n + 1) → ℤ) : ℤ :=
  ordSum (fun a => altForm (n + 1) a * y a) (fun a => altForm (n + 1) a * v a) -
    ordSum (fun a => altForm (n + 1) a * v a) (fun a => altForm (n + 1) a * y a)

/-- The row of coefficients of the form `⟨v, ·⟩`. -/
def pairRow (v : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ := fun k => pairing v (Pi.single k 1)

theorem ordSum_add_left {m : ℕ} (p p' q : Fin m → ℤ) : ordSum (p + p') q = ordSum p q + ordSum p' q := by
  simp only [ordSum, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem ordSum_add_right {m : ℕ} (p q q' : Fin m → ℤ) : ordSum p (q + q') = ordSum p q + ordSum p q' := by
  simp only [ordSum, Pi.add_apply, Finset.sum_add_distrib, add_mul]

theorem ordSum_smul_left {m : ℕ} (c : ℤ) (p q : Fin m → ℤ) : ordSum (c • p) q = c * ordSum p q := by
  simp only [ordSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

theorem ordSum_smul_right {m : ℕ} (c : ℤ) (p q : Fin m → ℤ) : ordSum p (c • q) = c * ordSum p q := by
  simp only [ordSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `⟨v, y⟩` as a bilinear map. -/
def pairingLin : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ pairing
    (fun v v' y => by
      have : (fun a => altForm (n + 1) a * (v + v') a) = (fun a => altForm (n + 1) a * v a) +
        fun a => altForm (n + 1) a * v' a := by ext a; simp [mul_add]
      rw [pairing, this, ordSum_add_left, ordSum_add_right, pairing, pairing]; ring)
    (fun c v y => by
      have : (fun a => altForm (n + 1) a * (c • v) a) = c • fun a => altForm (n + 1) a * v a := by
        ext a; simp [mul_left_comm]
      rw [pairing, this, ordSum_smul_left, ordSum_smul_right, pairing, smul_eq_mul]; ring)
    (fun v y y' => by
      have : (fun a => altForm (n + 1) a * (y + y') a) = (fun a => altForm (n + 1) a * y a) +
        fun a => altForm (n + 1) a * y' a := by ext a; simp [mul_add]
      rw [pairing, this, ordSum_add_left, ordSum_add_right, pairing, pairing]; ring)
    (fun c v y => by
      have : (fun a => altForm (n + 1) a * (c • y) a) = c • fun a => altForm (n + 1) a * y a := by
        ext a; simp [mul_left_comm]
      rw [pairing, this, ordSum_smul_left, ordSum_smul_right, pairing, smul_eq_mul]; ring)

theorem pairRow_dot (v y : Fin (n + 1) → ℤ) : pairRow v ⬝ᵥ y = pairing v y := by
  have h : y = ∑ k, y k • (Pi.single k 1 : Fin (n + 1) → ℤ) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [show pairing v y = pairingLin v y from rfl, h, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The form is preserved by the letters of the braid. -/
theorem pairing_letter (l : Fin (n + 1 - 1) × ℤˣ) (v y : Fin (n + 1) → ℤ) :
    pairing (letterInv l *ᵥ v) (letterInv l *ᵥ y) = pairing v y := by
  obtain ⟨i, j, -, -, hij, -, -, h2, h3⟩ := letter_action l
  have ha : altForm (n + 1) j = -altForm (n + 1) i := by rw [altForm, altForm, hij, pow_succ]; ring
  have g : ∀ v y : Fin (n + 1) → ℤ, ordSum (fun a => altForm (n + 1) a * (letterInv l *ᵥ v) a)
      (fun a => altForm (n + 1) a * (letterInv l *ᵥ y) a) -
        ordSum (fun a => altForm (n + 1) a * v a) (fun a => altForm (n + 1) a * y a) =
      (altForm (n + 1) i * (letterInv l *ᵥ v) i) * (altForm (n + 1) j * (letterInv l *ᵥ y) j) -
        (altForm (n + 1) i * v i) * (altForm (n + 1) j * y j) := fun v y => by
    refine ordSum_change hij (fun a ha hb => by rw [h2 v a ha hb])
      (fun a ha hb => by rw [h2 y a ha hb]) ?_ ?_ <;>
      rcases h3 with ⟨-, -, h5⟩ | ⟨-, -, h5⟩ <;> simp only [h5, ha] <;> ring
  have g1 := g v y
  have g2 := g y v
  simp only [pairing]
  rcases h3 with ⟨-, -, h5⟩ | ⟨-, -, h5⟩ <;>
    rw [(h5 v).1, (h5 y).2, ha] at g1 <;> rw [(h5 y).1, (h5 v).2, ha] at g2 <;>
    linear_combination g2 - g1

theorem pairing_burau (w : BraidWord (n + 1)) (v y : Fin (n + 1) → ℤ) :
    pairing (burauInt w *ᵥ v) (burauInt w *ᵥ y) = pairing v y := by
  induction w with
  | nil =>
    have hB : burauInt ([] : List _) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := burauInt_nil
    rw [hB, one_mulVec, one_mulVec]
  | cons l w ih =>
    have hB : burauInt (l :: w : List _) = letterMat l * burauInt w := burauInt_cons l w
    rw [← pairing_letter l, hB, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, letterInv_mul,
      Matrix.one_mul, ih]

/-- The rule `⟨v, e_i + e_j⟩ = v_i - v_j` for neighbours `i, j`. -/
theorem pairRow_add (v : Fin (n + 1) → ℤ) (i : Fin n) :
    pairRow v i.castSucc + pairRow v i.succ = v i.castSucc - v i.succ := by
  have h1 : ∀ k : Fin (n + 1), pairRow v k = altForm (n + 1) k *
      (∑ b ∈ Ioi k, altForm (n + 1) b * v b - ∑ a ∈ Iio k, altForm (n + 1) a * v a) := by
    intro k
    simp only [pairRow, pairing, ordSum]
    have e1 : ∀ b, (∑ a ∈ Iio b, altForm (n + 1) a * (Pi.single k 1 : Fin (n + 1) → ℤ) a) =
        if k < b then altForm (n + 1) k else 0 := fun b => by
      simp [Pi.single_apply, Finset.sum_ite_eq']
    have e2 : ∑ b, altForm (n + 1) b * v b * (if k < b then altForm (n + 1) k else 0) =
        altForm (n + 1) k * ∑ b ∈ Ioi k, altForm (n + 1) b * v b := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun b => k < b),
        Finset.sum_eq_zero (s := univ.filter fun b => ¬ k < b) (fun b hb => by
          simp [(Finset.mem_filter.1 hb).2]), add_zero]
      refine Finset.sum_congr (by ext b; simp) fun b hb => ?_
      rw [ite_eq_left (Finset.mem_Ioi.1 hb)]; ring
    simp only [e1]
    rw [e2]
    simp [Pi.single_apply, mul_sub, Finset.mul_sum]
  have ha : altForm (n + 1) i.succ = -altForm (n + 1) i.castSucc := by
    simp [altForm, pow_succ]
  have hs : altForm (n + 1) i.castSucc * altForm (n + 1) i.castSucc = 1 := by
    simp only [altForm]; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have h2 : ∀ f : Fin (n + 1) → ℤ, ∑ b ∈ Ioi i.castSucc, f b = f i.succ + ∑ b ∈ Ioi i.succ, f b := by
    intro f
    have : Ioi i.castSucc = insert i.succ (Ioi i.succ) := by
      ext a; simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]; omega
    rw [this, Finset.sum_insert (by simp)]
  have h3 : ∀ f : Fin (n + 1) → ℤ, ∑ b ∈ Iio i.succ, f b =
      f i.castSucc + ∑ b ∈ Iio i.castSucc, f b := by
    intro f
    have : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
      ext a; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]; omega
    rw [this, Finset.sum_insert (by simp)]
  rw [h1, h1, h2, h3, ha]
  linear_combination (v i.castSucc - v i.succ) * hs

/-! ### The lattice `K` and the two kernels of `N` -/

theorem adj_const {δ : Fin (n + 1) → ℤ} (h : ∀ i : Fin n, δ i.castSucc = δ i.succ) :
    δ = δ 0 • (1 : Fin (n + 1) → ℤ) := by
  ext k
  induction k using Fin.induction with
  | zero => simp
  | succ i ih => rw [← h i, ih]; simp

theorem adj_alt {δ : Fin (n + 1) → ℤ} (h : ∀ i : Fin n, δ i.castSucc + δ i.succ = 0) :
    δ = δ 0 • altForm (n + 1) := by
  ext k
  induction k using Fin.induction with
  | zero => simp [altForm]
  | succ i ih =>
    have h1 := h i
    have h2 : altForm (n + 1) i.succ = -altForm (n + 1) i.castSucc := by simp [altForm, pow_succ]
    rw [Pi.smul_apply, h2, smul_neg, ← Pi.smul_apply, ← ih]; linarith

/-- For an odd number of strands the alternating sum of `f_0` is `1`. -/
theorem alt_one (hn : Even n) : altForm (n + 1) ⬝ᵥ (1 : Fin (n + 1) → ℤ) = 1 := by
  simp only [altForm, dotProduct, Pi.one_apply, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k) (n + 1), Finset.sum_range_succ, hn.neg_one_pow]
  have : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i = 0 := by
    obtain ⟨m, rfl⟩ := hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + (m + 1) = m + m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, pow_succ]; ring
  rw [this, zero_add]

theorem pairing_one {v : Fin (n + 1) → ℤ} (hv : altForm (n + 1) ⬝ᵥ v = 0) :
    pairRow v ⬝ᵥ (1 : Fin (n + 1) → ℤ) = 0 := by
  have h1 : pairRow (1 : Fin (n + 1) → ℤ) = pairRow (1 : Fin (n + 1) → ℤ) 0 • altForm (n + 1) :=
    adj_alt fun i => by rw [pairRow_add]; simp
  have h2 : pairing (1 : Fin (n + 1) → ℤ) v = 0 := by
    rw [← pairRow_dot, h1, smul_dotProduct, hv, smul_zero]
  have h3 : pairing v (1 : Fin (n + 1) → ℤ) = -pairing (1 : Fin (n + 1) → ℤ) v := by
    simp only [pairing]; ring
  rw [pairRow_dot, h3, h2, neg_zero]

/-- The form `⟨·, ·⟩` has no kernel on the vectors with alternating sum `0`. -/
theorem eq_zero_of_pairRow (hn : Even n) {v : Fin (n + 1) → ℤ} (hv : altForm (n + 1) ⬝ᵥ v = 0)
    (h : pairRow v = 0) : v = 0 := by
  have h1 := adj_const (δ := v) fun i => by
    have := pairRow_add v i
    rw [h] at this; simp only [Pi.zero_apply] at this; linarith
  rw [h1, dotProduct_smul, alt_one hn, smul_eq_mul, mul_one] at hv
  rw [h1, hv, zero_smul]

theorem burau_fix_one (w : BraidWord (n + 1)) : burauInt w *ᵥ (1 : Fin (n + 1) → ℤ) = 1 := by
  have := TauCeti.KnotTheory.burau_sub_one_mulVec_one (-1 : ℤˣ) w.toBraid
  have h2 : (burauInt w - 1) *ᵥ (1 : Fin (n + 1) → ℤ) = 0 := by simpa only [burauInt] using this
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h2

theorem burau_fix_alt (w : BraidWord (n + 1)) :
    altForm (n + 1) ᵥ* burauInt w = altForm (n + 1) := by
  have h2 := alt_vecMul w
  rwa [vecMul_sub, vecMul_one, sub_eq_zero] at h2

theorem burau_vecMul_injective (w : BraidWord (n + 1)) {κ κ' : Fin (n + 1) → ℤ}
    (h : κ ᵥ* burauInt w = κ' ᵥ* burauInt w) : κ = κ' := by
  obtain ⟨Z, hZ⟩ : ∃ Z, burauInt w * Z = 1 :=
    ⟨_, Units.mul_inv (burau (n + 1) (-1 : ℤˣ) w.toBraid : GL (Fin (n + 1)) ℤ)⟩
  have := congrArg (· ᵥ* Z) h
  simpa only [vecMul_vecMul, hZ, vecMul_one] using this

theorem pairRow_burau (w : BraidWord (n + 1)) (v : Fin (n + 1) → ℤ) :
    pairRow (burauInt w *ᵥ v) ᵥ* burauInt w = pairRow v := by
  refine dotProduct_eq _ _ fun y => ?_
  rw [← dotProduct_mulVec, pairRow_dot, pairing_burau, pairRow_dot]

/-- **The lattice `K` of the paper**: the colourings of the closed braid with alternating sum `0`. -/
def colourings (w : BraidWord (n + 1)) : Submodule ℤ (Fin (n + 1) → ℤ) where
  carrier := {v | burauInt w *ᵥ v = v ∧ altForm (n + 1) ⬝ᵥ v = 0}
  zero_mem' := ⟨mulVec_zero _, dotProduct_zero _⟩
  add_mem' := fun ha hb => ⟨by rw [mulVec_add, ha.1, hb.1], by rw [dotProduct_add, ha.2, hb.2, add_zero]⟩
  smul_mem' := fun c v hv => ⟨by rw [mulVec_smul, hv.1], by rw [dotProduct_smul, hv.2, smul_zero]⟩

theorem pairRow_fix {w : BraidWord (n + 1)} {v : Fin (n + 1) → ℤ} (h : burauInt w *ᵥ v = v) :
    pairRow v ᵥ* burauInt w = pairRow v := by
  have := pairRow_burau w v; rwa [h] at this

theorem mem_leftKer_iff (w : BraidWord (n + 1)) (κ : Fin n → ℤ) : κ ∈ leftKer (redMat w) ↔
    (Fin.cons 0 κ : Fin (n + 1) → ℤ) ᵥ* burauInt w = (Fin.cons 0 κ : Fin (n + 1) → ℤ) := by
  set K : Fin (n + 1) → ℤ := Fin.cons 0 κ with hK
  have h1 : ∀ b : Fin n, (κ ᵥ* redMat w) b = K b.succ - (K ᵥ* burauInt w) b.succ := by
    intro b
    simp [redMat, vecMul, dotProduct, Fin.sum_univ_succ, hK, mul_sub, Finset.sum_sub_distrib,
      Matrix.one_apply]
  rw [mem_leftKer]
  constructor
  · intro h
    have h2 : ∀ b : Fin n, K b.succ - (K ᵥ* burauInt w) b.succ = 0 := fun b => by rw [← h1, h]; rfl
    have h3 : (K - K ᵥ* burauInt w) ⬝ᵥ (1 : Fin (n + 1) → ℤ) = 0 := by
      rw [sub_dotProduct, ← dotProduct_mulVec, burau_fix_one, sub_self]
    rw [dotProduct, Fin.sum_univ_succ, Finset.sum_eq_zero (fun b _ => by
      rw [Pi.sub_apply, h2, zero_mul])] at h3
    ext b
    refine Fin.cases ?_ (fun b => ?_) b
    · simp only [Pi.sub_apply, Pi.one_apply, mul_one, add_zero] at h3; linarith
    · linarith [h2 b]
  · intro h
    ext b; rw [h1, h, sub_self]; rfl

/-- The map from `K` to the left kernel of `N`: the form `⟨v, ·⟩` minus a multiple of the alternating
form. -/
def toLeft (w : BraidWord (n + 1)) : colourings w →ₗ[ℤ] leftKer (redMat w) where
  toFun v := ⟨fun a => (pairRow v.1 - pairRow v.1 0 • altForm (n + 1)) a.succ, by
    rw [mem_leftKer_iff]
    have h : (Fin.cons 0 fun a : Fin n => (pairRow v.1 - pairRow v.1 0 • altForm (n + 1)) a.succ :
        Fin (n + 1) → ℤ) = pairRow v.1 - pairRow v.1 0 • altForm (n + 1) := by
      ext a; refine Fin.cases ?_ (fun a => rfl) a; simp [altForm]
    rw [h, sub_vecMul, smul_vecMul, burau_fix_alt, pairRow_fix v.2.1]⟩
  map_add' v v' := by
    ext a
    have : pairRow (v.1 + v'.1) = pairRow v.1 + pairRow v'.1 := by
      ext k; exact LinearMap.map_add₂ pairingLin v.1 v'.1 _
    simp [this]; ring
  map_smul' c v := by
    ext a
    have : pairRow (c • v.1) = c • pairRow v.1 := by
      ext k; exact LinearMap.map_smul₂ pairingLin c v.1 _
    change pairRow (c • v.1) a.succ - pairRow (c • v.1) 0 * altForm (n + 1) a.succ =
      c * (pairRow v.1 a.succ - pairRow v.1 0 * altForm (n + 1) a.succ)
    rw [this]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem ext_toLeft (w : BraidWord (n + 1)) (v : colourings w) :
    (Fin.cons 0 (toLeft w v : Fin n → ℤ) : Fin (n + 1) → ℤ) =
      pairRow v.1 - pairRow v.1 0 • altForm (n + 1) := by
  ext a; refine Fin.cases ?_ (fun a => rfl) a; simp [altForm]

/-- The map from `K` to the right kernel of `N`: `v` minus a multiple of `f_0`. -/
def toRight (w : BraidWord (n + 1)) : colourings w →ₗ[ℤ] rightKer (redMat w) where
  toFun v := ⟨fun a => (v.1 - v.1 0 • (1 : Fin (n + 1) → ℤ)) a.succ, by
    refine LinearMap.mem_ker.2 ((redMat_mulVec_eq_zero w _).2 ?_)
    have h : (Fin.cons 0 fun a : Fin n => (v.1 - v.1 0 • (1 : Fin (n + 1) → ℤ)) a.succ :
        Fin (n + 1) → ℤ) = v.1 - v.1 0 • (1 : Fin (n + 1) → ℤ) := by
      ext a; refine Fin.cases ?_ (fun a => rfl) a; simp
    rw [h, mulVec_sub, mulVec_smul, burau_fix_one, v.2.1]⟩
  map_add' v v' := by ext a; simp; ring
  map_smul' c v := by ext a; simp; ring

theorem ext_toRight (w : BraidWord (n + 1)) (v : colourings w) :
    (Fin.cons 0 (toRight w v : Fin n → ℤ) : Fin (n + 1) → ℤ) =
      v.1 - v.1 0 • (1 : Fin (n + 1) → ℤ) := by
  ext a; refine Fin.cases ?_ (fun a => rfl) a; simp

theorem toRight_bijective (hn : Even n) (w : BraidWord (n + 1)) : Function.Bijective (toRight w) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 := ext_toRight w v
    rw [hv] at h1
    have h2 : v.1 = v.1 0 • (1 : Fin (n + 1) → ℤ) := by
      rw [← sub_eq_zero, ← h1]; ext a; refine Fin.cases rfl (fun a => rfl) a
    have h3 := v.2.2
    rw [h2, dotProduct_smul, alt_one hn, smul_eq_mul, mul_one] at h3
    exact Subtype.ext (by rw [h2, h3, zero_smul]; rfl)
  · intro y
    set z : Fin (n + 1) → ℤ := Fin.cons 0 (y : Fin n → ℤ) with hz
    have hy : burauInt w *ᵥ z = z := (redMat_mulVec_eq_zero w _).1 (LinearMap.mem_ker.1 y.2)
    refine ⟨⟨z - (altForm (n + 1) ⬝ᵥ z) • (1 : Fin (n + 1) → ℤ), ?_, ?_⟩, ?_⟩
    · rw [mulVec_sub, mulVec_smul, burau_fix_one, hy]
    · rw [dotProduct_sub, dotProduct_smul, alt_one hn, smul_eq_mul, mul_one, sub_self]
    · ext a; simp [toRight, hz]

theorem toLeft_bijective (hn : Even n) (w : BraidWord (n + 1)) : Function.Bijective (toLeft w) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 := ext_toLeft w v
    rw [hv] at h1
    have h2 : pairRow v.1 = pairRow v.1 0 • altForm (n + 1) := by
      rw [← sub_eq_zero, ← h1]; ext a; refine Fin.cases rfl (fun a => rfl) a
    have h3 := pairing_one v.2.2
    rw [h2, smul_dotProduct, alt_one hn, smul_eq_mul, mul_one] at h3
    exact Subtype.ext (eq_zero_of_pairRow hn v.2.2 (by rw [h2, h3, zero_smul]))
  · intro κ
    set K : Fin (n + 1) → ℤ := Fin.cons 0 (κ : Fin n → ℤ) with hK
    have hKB : K ᵥ* burauInt w = K := (mem_leftKer_iff w _).1 κ.2
    set c : ℤ := K ⬝ᵥ (1 : Fin (n + 1) → ℤ)
    set K' : Fin (n + 1) → ℤ := K - c • altForm (n + 1) with hK'
    have hK'1 : K' ⬝ᵥ (1 : Fin (n + 1) → ℤ) = 0 := by
      rw [hK', sub_dotProduct, smul_dotProduct, alt_one hn, smul_eq_mul, mul_one, sub_self]
    have hK'B : K' ᵥ* burauInt w = K' := by rw [hK', sub_vecMul, smul_vecMul, burau_fix_alt, hKB]
    let u : Fin (n + 1) → ℤ := fun a => -(2 * ∑ b ∈ Iio a, K' b + K' a)
    let v : Fin (n + 1) → ℤ := u - (altForm (n + 1) ⬝ᵥ u) • (1 : Fin (n + 1) → ℤ)
    have hv : altForm (n + 1) ⬝ᵥ v = 0 := by
      rw [dotProduct_sub, dotProduct_smul, alt_one hn, smul_eq_mul, mul_one, sub_self]
    have hd : ∀ i : Fin n, v i.castSucc - v i.succ = K' i.castSucc + K' i.succ := by
      intro i
      have : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
        ext a; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ]; omega
      simp only [v, u, Pi.sub_apply, Pi.smul_apply, Pi.one_apply]
      rw [this, Finset.sum_insert (by simp)]; ring
    have hp : pairRow v = K' := by
      have h1 := adj_alt (δ := pairRow v - K') fun i => by
        have := pairRow_add v i
        simp only [Pi.sub_apply]; linarith [hd i]
      have h2 : (pairRow v - K') ⬝ᵥ (1 : Fin (n + 1) → ℤ) = 0 := by
        rw [sub_dotProduct, pairing_one hv, hK'1, sub_self]
      rw [h1, smul_dotProduct, alt_one hn, smul_eq_mul, mul_one] at h2
      rw [h2, zero_smul] at h1
      exact sub_eq_zero.1 h1
    have hBv : burauInt w *ᵥ v = v := by
      have h1 : pairRow (burauInt w *ᵥ v) = pairRow v :=
        burau_vecMul_injective w (by rw [pairRow_burau, hp, hK'B])
      have h2 : pairRow (burauInt w *ᵥ v - v) = 0 := by
        ext k
        have := LinearMap.map_sub₂ pairingLin (burauInt w *ᵥ v) v (Pi.single k 1)
        exact this.trans (sub_eq_zero.2 (congrFun h1 k))
      refine sub_eq_zero.1 (eq_zero_of_pairRow hn ?_ h2)
      rw [dotProduct_sub, dotProduct_mulVec, burau_fix_alt, sub_self]
    refine ⟨⟨v, hBv, hv⟩, Subtype.ext ?_⟩
    ext a
    change (pairRow v - pairRow v 0 • altForm (n + 1)) a.succ = _
    rw [hp, hK']
    simp [altForm, hK]

section

variable {H : Type*} [AddCommGroup H]

/-- **Theorem A for nullity 2 with one basis on both sides**, for an odd number `n + 1` of strands. For
every basis `k_1, k_2` of the lattice `K` one has `c_0 = 0` and
`c_1 = ± |Tors H| · Q(k_1, k_2; k_1, k_2)`. -/
theorem theoremA_common (hn : Even n) (w : BraidWord (n + 1)) (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w)
    (k : Basis (Fin 2) ℤ (colourings w)) (m : ℤ) (c : Polynomial ℤ)
    (hV : IsExpansion w.closure.jonesPolynomial m c) :
    c.coeff 0 = 0 ∧ ∃ ε : ℤˣ, c.coeff 1 = ε * (Nat.card (Submodule.torsion ℤ H) : ℤ) *
      qForm w (pairRow (k 0).1) (pairRow (k 1).1) (k 0).1 (k 1).1 := by
  let κ := k.map (LinearEquiv.ofBijective _ (toLeft_bijective hn w))
  let y := k.map (LinearEquiv.ofBijective _ (toRight_bijective hn w))
  obtain ⟨h0, ε, h1⟩ := theoremA_two w e κ y m c hV
  refine ⟨h0, ε, h1.trans ?_⟩
  have e1 : ∀ i, (Fin.cons 0 (κ i : Fin n → ℤ) : Fin (n + 1) → ℤ) =
      pairRow (k i).1 - pairRow (k i).1 0 • altForm (n + 1) := fun i => by
    rw [← ext_toLeft]; simp [κ]
  have e2 : ∀ i, (Fin.cons 0 (y i : Fin n → ℤ) : Fin (n + 1) → ℤ) =
      (k i).1 - (k i).1 0 • (1 : Fin (n + 1) → ℤ) := fun i => by
    rw [← ext_toRight]; simp [y]
  rw [e1, e1, e2, e2, qForm_normalise (pairRow_fix (k 0).2.1) (pairRow_fix (k 1).2.1) (k 0).2.1
    (k 1).2.1]

/-- If `H` has rank `ν`, the lattice `K` has a basis with `ν` elements. -/
theorem exists_common_basis [Module.Finite ℤ H] (hn : Even n) (w : BraidWord (n + 1))
    (e : (H × ℤ) ≃ₗ[ℤ] colouringModule w) {ν : ℕ} (hr : finrank ℤ H = ν) :
    Nonempty (Basis (Fin ν) ℤ (colourings w)) := by
  obtain ⟨y⟩ := (exists_bases w e hr).2
  exact ⟨y.map (LinearEquiv.ofBijective _ (toRight_bijective hn w)).symm⟩

end

end JonesFitting
