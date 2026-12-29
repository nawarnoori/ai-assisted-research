import Weighted.Curves
import Weighted.Operators
import JonesFitting.CutTrace

/-!
# The trace of a product of the operators `h_i`

Lemma 8.2 of paper I. `tr` is the sum over the states with an empty first place, weighted with `t`
to the number of occupied places. For a product of operators `h_i` it is a power of `t` times
`x ^ (ℓ - 1)`, with `ℓ` the number of closed curves of the closed picture and `x = 1 + t`.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb JonesFitting

namespace Weighted

variable {A : Type*} [CommRing A] {k n : ℕ}

/-- The trace of the paper: `tr(Y) = ∑ t ^ |I| ⟨I|Y|I⟩` over the sets `I` that do not contain the
first place. A state is `false` at the occupied places. -/
def tr (t : A) (Y : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A) : A :=
  ∑ s, if s 0 = true then t ^ (occ s).card * Y s s else 0

theorem tr_add (t : A) (Y Z : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A) :
    tr t (Y + Z) = tr t Y + tr t Z := by
  simp only [tr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [mul_add]

theorem tr_zero (t : A) : tr t (0 : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A) = 0 := by
  simp [tr]

theorem tr_smul (t r : A) (Y : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A) :
    tr t (r • Y) = r * tr t Y := by
  simp only [tr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul]; ring
  · simp

theorem tr_sum {ι : Type*} (S : Finset ι) (t : A)
    (Y : ι → Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A) :
    tr t (∑ i ∈ S, Y i) = ∑ i ∈ S, tr t (Y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tr_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tr_add, ih]

/-- The weight of an occupied place: `0` at the first place, which must be empty, and `t` else. -/
def wt (t : A) (l : Fin (n + 1)) : A := if l = 0 then 0 else t

theorem prod_wt (t : A) (s : Fin (n + 1) → Bool) :
    ∏ l ∈ occ s, wt t l = if s 0 = true then t ^ (occ s).card else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl (g := fun _ => t), Finset.prod_const]
    intro l hl
    rw [wt, ite_eq_right]
    rintro rfl
    rw [mem_occ, h] at hl
    exact absurd hl (by simp)
  · exact Finset.prod_eq_zero (i := 0) ((mem_occ _ _).2 (by simpa using h)) (by simp [wt])

theorem tr_eq_trace (t : A) (Y : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A) :
    tr t Y = trace (diagonal (fun s => ∏ l ∈ occ s, wt t l) * Y) := by
  simp only [tr, trace, Matrix.diag_apply, diagonal_mul, prod_wt, ite_mul, zero_mul]

theorem tr_map {B : Type*} [CommRing B] (f : A →+* B) (t : A)
    (Y : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A) : tr (f t) (Y.map f) = f (tr t Y) := by
  rw [tr, tr, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- The product of the operators `h_{i m}` over the levels `m` with `b m = true`. -/
def turnOp (t : A) (i : Fin k → Fin n) (b : Fin k → Bool) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A :=
  (List.ofFn fun m => if b m then hop t (i m).castSucc (i m).succ else 1).prod

theorem hop_map {B : Type*} [CommRing B] (f : A →+* B) (t : A) (j l : Fin n) :
    (hop t j l).map f = hop (f t) j l := by
  ext s u
  simp only [hop, gen_apply, Matrix.map_apply, cup, cap]
  cases s j <;> cases s l <;> cases u j <;> cases u l <;> simp [apply_ite f]

theorem turnOp_map {B : Type*} [CommRing B] (f : A →+* B) (t : A) (i : Fin k → Fin n)
    (b : Fin k → Bool) : (turnOp t i b).map f = turnOp (f t) i b := by
  have h : ∀ Y : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) A, Y.map f = f.mapMatrix Y :=
    fun _ => rfl
  rw [h, turnOp, map_list_prod, List.map_ofFn, turnOp]
  congr 2
  funext m
  simp only [Function.comp_apply]
  split_ifs
  · rw [← h, hop_map]
  · exact map_one _

/-- The number of turn-backs. -/
def turns (b : Fin k → Bool) : ℕ := (univ.filter fun m => b m = true).card

/-! ### Comparison with TauCeti's trace -/

section
variable {R : Type} [CommRing R] (q : Rˣ)

/-- The diagonal change of basis: `(-q)` to the sum of the occupied places. -/
def level (s : Fin n → Bool) : ℕ := ∑ l ∈ occ s, (l : ℕ)

theorem sum_occ (s : Fin n → Bool) (f : Fin n → ℕ) :
    ∑ l ∈ occ s, f l = ∑ l, if s l = false then f l else 0 := by
  rw [← Finset.sum_filter]; rfl

theorem spinGenerator_gauge {j l : Fin n} (h : (l : ℕ) = j + 1) (s u : Fin n → Bool) :
    spinGenerator q j l s u * (-(q : R)) ^ level u =
      -(q : R) * ((-(q : R)) ^ level s * hop (((q⁻¹ : Rˣ) : R) ^ 2) j l s u) := by
  have hjl : j ≠ l := by rintro rfl; omega
  rw [spinGenerator_apply, hop, gen_apply]
  split_ifs with hA
  · have hsplit : ∀ v : Fin n → Bool, level v =
        (if v j = false then (j : ℕ) else 0) + (if v l = false then (j : ℕ) + 1 else 0) +
          ∑ m ∈ (univ.erase j).erase l, if v m = false then (m : ℕ) else 0 := by
      intro v
      rw [level, sum_occ, ← Finset.add_sum_erase _ _ (mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hjl.symm, mem_univ l⟩), h, add_assoc]
    have hrest : ∑ m ∈ (univ.erase j).erase l, (if s m = false then (m : ℕ) else 0) =
        ∑ m ∈ (univ.erase j).erase l, if u m = false then (m : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
      rw [hA m (by simp [hm.1, hm.2])]
    rw [hsplit s, hsplit u, hrest]
    generalize ∑ m ∈ (univ.erase j).erase l, (if u m = false then (m : ℕ) else 0) = c
    have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
    cases s j <;> cases s l <;> cases u j <;> cases u l <;>
      simp [cup, cap, pow_add, pow_succ]
    · linear_combination (-(((q⁻¹ : Rˣ) : R) * (-(q : R)) ^ (j : ℕ) * (-(q : R)) ^ c)) * hq
    · ring
    · linear_combination (-((-(q : R)) ^ (j : ℕ) * (-(q : R)) ^ c) *
        ((q : R) * ((q⁻¹ : Rˣ) : R) + 1)) * hq
  · simp

theorem prod_gauge (t : R) (ht : t = ((q⁻¹ : Rˣ) : R) ^ 2) (w : List (Fin n)) (s u : Fin (n + 1) → Bool) :
    (w.map fun i => spinGenerator q i.castSucc i.succ).prod s u * (-(q : R)) ^ level u =
      (-(q : R)) ^ w.length * ((-(q : R)) ^ level s *
        (w.map fun i => hop t i.castSucc i.succ).prod s u) := by
  subst ht
  induction w generalizing s with
  | nil => by_cases h : s = u <;> simp [h]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc, ih, List.length_cons]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := spinGenerator_gauge q (j := i.castSucc) (l := i.succ) (by simp) s v
    linear_combination ((-(q : R)) ^ w.length *
      (w.map fun i => hop (((q⁻¹ : Rˣ) : R) ^ 2) i.castSucc i.succ).prod v u) * this

theorem spinWeight_eq (s : Fin n → Bool) :
    spinWeight q s = (-(q : R)) ^ n * (((q⁻¹ : Rˣ) : R) ^ 2) ^ (occ s).card := by
  have hw : ∀ l, markovWeight q (s l) =
      -(q : R) * if s l = false then ((q⁻¹ : Rˣ) : R) ^ 2 else 1 := by
    intro l
    cases s l
    · rw [markovWeight_false]
      simp only [ite_true]
      linear_combination (((q⁻¹ : Rˣ) : R)) * q.mul_inv
    · simp
  rw [spinWeight_def]
  simp only [hw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

theorem length_pick (i : Fin k → Fin n) (b : Fin k → Bool) : (pick i b).length = turns b := by
  rw [pick, List.length_flatten, List.map_ofFn, List.sum_ofFn, turns, Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

/-- The comparison over a ring in which `t` has the square root `q⁻¹`. -/
theorem tr_turnOp_of_root (hreg : IsLeftRegular (-((q : R) + ((q⁻¹ : Rˣ) : R))))
    (i : Fin k → Fin n) (b : Fin k → Bool) :
    (-(q : R)) ^ (n + 1 + turns b) * tr (((q⁻¹ : Rˣ) : R) ^ 2) (turnOp (((q⁻¹ : Rˣ) : R) ^ 2) i b) =
      (-(q : R)) ^ curves i b * (1 + ((q⁻¹ : Rˣ) : R) ^ 2) ^ (curves i b - 1) := by
  set δ := -((q : R) + ((q⁻¹ : Rˣ) : R)) with hδ
  set t := ((q⁻¹ : Rˣ) : R) ^ 2 with ht
  have h1 := trace_eq_pow_curves i b R δ _ (isMarkovTrace_markovTrace q hδ)
  have h2 := neg_q_mul_markovTrace q hδ n (prodE δ (pick i b))
  have h3 : spinRep q hδ (prodE δ (pick i b)) =
      ((pick i b).map fun i => spinGenerator q i.castSucc i.succ).prod := by
    rw [prodE, map_list_prod, List.map_map]
    congr 2
  have h4 : turnOp t i b = ((pick i b).map fun i => hop t i.castSucc i.succ).prod := by
    rw [prod_map_pick (fun i : Fin n => hop t i.castSucc i.succ)]; rfl
  have h5 : openTrace q (spinRep q hδ (prodE δ (pick i b))) =
      (-(q : R)) ^ (n + 1 + turns b) * tr t (turnOp t i b) := by
    rw [h3, h4, openTrace, openProj, ← mul_assoc, diagonal_mul_diagonal, tr, Finset.mul_sum, trace]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.diag_apply, diagonal_mul]
    have h6 := prod_gauge q t ht (pick i b) s s
    have hu : IsUnit ((-(q : R)) ^ level s) := (q.isUnit.neg).pow _
    have h7 : ((pick i b).map fun i => spinGenerator q i.castSucc i.succ).prod s s =
        (-(q : R)) ^ (pick i b).length * ((pick i b).map fun i => hop t i.castSucc i.succ).prod s s := by
      refine hu.mul_right_cancel ?_
      rw [h6]; ring
    rw [h7, spinWeight_eq, length_pick]
    split_ifs
    · rw [pow_add]; ring
    · simp
  obtain ⟨c, hc⟩ : ∃ c, curves i b = c + 1 := ⟨curves i b - 1, by have := curves_pos i b; omega⟩
  have h8 : -(q : R) * δ ^ c = openTrace q (spinRep q hδ (prodE δ (pick i b))) := by
    apply hreg
    change δ * _ = δ * _
    rw [← h2]
    have : markovTrace q hδ (prodE δ (pick i b)) = δ ^ curves i b := h1
    rw [this, hc]; ring
  rw [← h5, ← h8, hc, Nat.add_sub_cancel]
  have hd : δ = -(q : R) * (1 + t) := by
    rw [hδ, ht]; linear_combination ((q⁻¹ : Rˣ) : R) * q.mul_inv
  rw [hd, mul_pow]; ring

end

/-- The number of strands, of turn-backs and of closed curves have an even sum. The paper assumes
this in Lemma 8.2 and proves it separately; it holds for every picture. -/
theorem even_curves (i : Fin k → Fin n) (b : Fin k → Bool) :
    Even (n + 1 + turns b + curves i b) := by
  have h1 := tr_turnOp_of_root (R := ℚ) (Units.mk0 2 two_ne_zero)
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by simp; norm_num)) i b
  have h2 := tr_turnOp_of_root (R := ℚ) (-Units.mk0 2 two_ne_zero)
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by simp; norm_num)) i b
  simp only [Units.val_neg, inv_neg, neg_neg, Even.neg_pow even_two, Units.val_inv_eq_inv_val,
    Units.val_mk0] at h1 h2
  set T := tr ((2 : ℚ)⁻¹ ^ 2) (turnOp ((2 : ℚ)⁻¹ ^ 2) i b)
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [neg_pow (2 : ℚ) (n + 1 + turns b), neg_pow (2 : ℚ) (curves i b), mul_assoc, h2] at h1
  have h3 : ((-1 : ℚ)) ^ (n + 1 + turns b) = -(-1) ^ curves i b := by
    rcases Nat.even_or_odd (curves i b) with h | h
    · rw [h.neg_one_pow, (Nat.odd_add.1 hodd |>.2 h).neg_one_pow]
    · rw [h.neg_one_pow, neg_neg, Even.neg_one_pow]
      by_contra h'
      rw [Nat.not_even_iff_odd] at h'
      exact (Nat.not_even_iff_odd.2 hodd) (h'.add_odd h)
  rw [h3] at h1
  have h4 : (-1 : ℚ) ^ curves i b * ((2 : ℚ) ^ curves i b * (1 + (2 : ℚ)⁻¹ ^ 2) ^ (curves i b - 1)) = 0 := by
    linarith
  have : (-1 : ℚ) ^ curves i b * ((2 : ℚ) ^ curves i b * (1 + (2 : ℚ)⁻¹ ^ 2) ^ (curves i b - 1)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
  exact this h4

open Polynomial in
/-- Lemma 8.2 with `t` a variable over the integers. -/
theorem tr_turnOp_int (i : Fin k → Fin n) (b : Fin k → Bool) :
    (X : ℤ[X]) ^ curves i b * tr X (turnOp X i b) =
      X ^ ((n + 1 + turns b + curves i b) / 2) * (1 + X) ^ (curves i b - 1) := by
  let φ : ℤ[X] →+* LaurentPolynomial ℤ :=
    (Polynomial.toLaurent (R := ℤ)).comp (expand ℤ 2 : ℤ[X] →ₐ[ℤ] ℤ[X]).toRingHom
  have hφ : Function.Injective φ :=
    Polynomial.toLaurent_injective.comp (Polynomial.expand_injective (by norm_num))
  have hX : φ X = LaurentPolynomial.T 1 ^ 2 := by simp [φ]
  let q : (LaurentPolynomial ℤ)ˣ := ⟨LaurentPolynomial.T (-1), LaurentPolynomial.T 1,
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  have hq : ((q⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := rfl
  have hne : -((q : LaurentPolynomial ℤ) + ((q⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) ≠ 0 := by
    intro h
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
    rw [hq, show (q : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) from rfl] at this
    simp at this
  have h := tr_turnOp_of_root q (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hne) i b
  apply hφ
  have hab := q.mul_inv
  rw [hq] at h hab
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_add, map_one, ← tr_map, turnOp_map, hX]
  set a := (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
  set Z := tr (a ^ 2) (turnOp (a ^ 2) i b)
  set y := (1 + a ^ 2) ^ (curves i b - 1)
  obtain ⟨e, he⟩ := even_curves i b
  rw [show (n + 1 + turns b + curves i b) / 2 = e by omega]
  have hp : ∀ m : ℕ, (-a) ^ m * (-(q : LaurentPolynomial ℤ)) ^ m = 1 := fun m => by
    rw [← mul_pow, show -a * -(q : LaurentPolynomial ℤ) = 1 by linear_combination hab, one_pow]
  have h' : (-a) ^ curves i b * Z = (-a) ^ (n + 1 + turns b) * y := by
    linear_combination ((-a) ^ (n + 1 + turns b) * (-a) ^ curves i b) * h -
      ((-a) ^ curves i b * Z) * hp (n + 1 + turns b) + ((-a) ^ (n + 1 + turns b) * y) * hp (curves i b)
  have e1 : ∀ m : ℕ, (a ^ 2) ^ m = (-a) ^ m * (-a) ^ m := fun m => by rw [← mul_pow]; congr 1; ring
  have e2 : (-a) ^ e * (-a) ^ e = (-a) ^ (n + 1 + turns b) * (-a) ^ curves i b := by
    rw [← pow_add, ← pow_add, he]
  rw [e1, e1, e2]
  linear_combination (-a) ^ curves i b * h'

/-- **Lemma 8.2 of the paper**, without division: for every element `t` of a commutative ring. -/
theorem tr_turnOp (t : A) (i : Fin k → Fin n) (b : Fin k → Bool) :
    t ^ curves i b * tr t (turnOp t i b) =
      t ^ ((n + 1 + turns b + curves i b) / 2) * (1 + t) ^ (curves i b - 1) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom A) t) (tr_turnOp_int i b)
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_add, map_one, ← tr_map, turnOp_map,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
  exact h

/-- **Lemma 8.2 of the paper**: if `t` is a unit then `tr` of a product of `c` operators `h_i` on
`N = n + 1` places is `t ^ ((N + c - ℓ) / 2) x ^ (ℓ - 1)`. The exponent of `t` is an integer. -/
theorem lemma_trace (t : Aˣ) (i : Fin k → Fin n) (b : Fin k → Bool) :
    tr (t : A) (turnOp (t : A) i b) =
      ((t ^ (((n + 1 : ℕ) + turns b - curves i b : ℤ) / 2) : Aˣ) : A) *
        (1 + (t : A)) ^ (curves i b - 1) := by
  have h := tr_turnOp (t : A) i b
  obtain ⟨e, he⟩ := even_curves i b
  rw [show (n + 1 + turns b + curves i b) / 2 = e by omega] at h
  have hu : IsUnit ((t : A) ^ curves i b) := t.isUnit.pow _
  refine hu.mul_left_cancel ?_
  rw [h, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 2
  rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_add]
  congr 1
  omega

end Weighted
