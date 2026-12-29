import PaperB.Chi

/-!
# The braid `u`

The 52 letters of `u` are those of the paper. The action of `u` on `M` is a finite computation with
polynomials in `s` over the field with two elements. Such a polynomial is a list of truth values, and
the kernel of Lean does the computation.
-/

open TauCeti TauCeti.TemperleyLieb TauCeti.BraidGroup

namespace PaperB

/-- The word `aᵏ`, where `a = σ₁ σ₃⁻¹`. -/
def aPow (k : ℕ) : BraidWord 4 := (List.replicate k [(0, 1), (2, -1)]).flatten

/-- The word `a⁻ᵏ`. -/
def aNeg (k : ℕ) : BraidWord 4 := (List.replicate k [(2, 1), (0, -1)]).flatten

/-- The word `bᵏ`, where `b = σ₂ a σ₂⁻¹`. -/
def bPow (k : ℕ) : BraidWord 4 := (1, 1) :: aPow k ++ [(1, -1)]

/-- The braid word `u = a⁻¹ b² a b² a b³ a b³ a b a⁻¹ b a⁻²` of the paper. -/
def uWord : BraidWord 4 :=
  aNeg 1 ++ bPow 2 ++ aPow 1 ++ bPow 2 ++ aPow 1 ++ bPow 3 ++ aPow 1 ++ bPow 3 ++ aPow 1 ++ bPow 1 ++
    aNeg 1 ++ bPow 1 ++ aNeg 2

/-- The letters of `u`, as they are printed in the paper. -/
theorem uWord_eq : uWord =
    [(2, 1), (0, -1), (1, 1), (0, 1), (2, -1), (0, 1), (2, -1), (1, -1), (0, 1), (2, -1), (1, 1),
      (0, 1), (2, -1),
     (0, 1), (2, -1), (1, -1), (0, 1), (2, -1), (1, 1), (0, 1), (2, -1), (0, 1), (2, -1), (0, 1),
      (2, -1), (1, -1),
     (0, 1), (2, -1), (1, 1), (0, 1), (2, -1), (0, 1), (2, -1), (0, 1), (2, -1), (1, -1), (0, 1),
      (2, -1), (1, 1),
     (0, 1), (2, -1), (1, -1), (2, 1), (0, -1), (1, 1), (0, 1), (2, -1), (1, -1), (2, 1), (0, -1),
      (2, 1), (0, -1)] := by
  decide

theorem length_uWord : uWord.length = 52 := by decide

theorem u_mem_N : uWord.toBraid ∈ N := by
  have : N.Normal := Subgroup.normalClosure_normal
  have h : (QuotientGroup.mk' N) (sigma 0) = QuotientGroup.mk' N (sigma 2) := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change QuotientGroup.mk' N _ = 1
  rw [uWord_eq]
  simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, map_mul, map_inv, h, map_one,
    Units.val_one, Units.val_neg, zpow_one, zpow_neg_one]
  group

theorem permHom_toBraid (w : BraidWord 4) : permHom 4 w.toBraid =
    (w.map fun x => Equiv.swap ((![0, 1, 2] : Fin 3 → Fin 4) x.1)
      ((![1, 2, 3] : Fin 3 → Fin 4) x.1)).prod := by
  induction w with
  | nil => rw [BraidWord.toBraid_nil, map_one]; rfl
  | cons x w ih =>
    obtain ⟨i, ε⟩ := x
    have e : permHom 4 (sigma i ^ (ε : ℤ)) = transposition i := by
      rw [map_zpow, permHom_sigma]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · rw [Units.val_neg, Units.val_one, zpow_neg_one, inv_eq_iff_mul_eq_one]
        exact transposition_mul_self i
    rw [BraidWord.toBraid_cons, map_mul, e, ih, List.map_cons, List.prod_cons,
      transposition_eq_swap, strand4, strandSucc4]

theorem u_pure : uWord.toBraid ∈ pureSubgroup 4 := by
  rw [mem_pureSubgroup, permHom_toBraid]
  decide +kernel

/-! ### Polynomials over the field with two elements as lists -/

/-- The sum of two polynomials. -/
def addL : List Bool → List Bool → List Bool
  | [], m => m
  | l, [] => l
  | x :: l, y :: m => xor x y :: addL l m

/-- The sum of the monomials with the given exponents. -/
def monos (ks : List ℕ) : List Bool :=
  ks.foldr (fun k l => addL (List.replicate k false ++ [true]) l) []

/-- Two lists describe the same polynomial. -/
def sameL (l m : List Bool) : Bool := (addL l m).all (!·)

/-- Three polynomials. -/
abbrev Vec := List Bool × List Bool × List Bool

/-- The action of a letter. The result has been multiplied by `a⁻¹` or by `a⁻³`, so that no negative
powers of `s` occur. -/
def stepL (x : Fin (4 - 1) × ℤˣ) (v : Vec) : Vec :=
  let up := fun l : List Bool => false :: false :: l
  let new := fun l m : List Bool => addL (if x.2 = 1 then up l else l) (false :: m)
  let old := fun l : List Bool => if x.2 = 1 then l else up l
  if x.1 = 0 then (new v.1 v.2.1, old v.2.1, old v.2.2)
  else if x.1 = 1 then (old v.1, new v.2.1 (addL v.1 v.2.2), old v.2.2)
  else (old v.1, old v.2.1, new v.2.2 v.2.1)

/-- The action of a word. -/
def runL (w : BraidWord 4) (v : Vec) : Vec := w.foldr stepL v

/-- The exponent of the factor by which the action of a word has been multiplied. -/
def scale (w : BraidWord 4) : ℕ := (w.map fun x => if x.2 = 1 then 1 else 3).sum

def sameV (v w : Vec) : Bool := sameL v.1 w.1 && sameL v.2.1 w.2.1 && sameL v.2.2 w.2.2

theorem scale_u : scale uWord = 104 := by decide

/-- The computation of `u v`, multiplied by a power of `s`. -/
theorem run_v : sameV (runL uWord (monos [1], monos [0, 2], monos [3]))
    (monos [53], monos [52, 54], monos [55]) = true := by decide +kernel

/-- The computation of `u cup_1`. -/
theorem run_1 : sameV (runL uWord (monos [0], [], []))
    (monos [52, 50, 54, 56, 60], monos [49, 53, 55, 59, 51, 55, 57, 61], monos [52, 56, 58, 62]) =
    true := by decide +kernel

/-- The computation of `u cup_2`. -/
theorem run_2 : sameV (runL uWord ([], monos [0], []))
    (monos [45, 49, 51, 55, 49, 51, 53, 55, 59, 63],
      monos [52, 48, 50, 52, 54, 58, 62, 50, 52, 54, 56, 60, 64],
      monos [51, 53, 55, 57, 61, 65]) = true := by decide +kernel

section Eval

variable {R : Type*} [CommRing R]

/-- The value of a polynomial. -/
def ev (s : R) : List Bool → R
  | [] => 0
  | x :: l => (if x then 1 else 0) + s * ev s l

variable [CharP R 2]

theorem ev_add (s : R) : ∀ l m, ev s (addL l m) = ev s l + ev s m
  | [], m => by simp [addL, ev]
  | x :: l, [] => by simp [addL, ev]
  | x :: l, y :: m => by
    have h0 := two_zero (R := R)
    simp only [addL, ev, ev_add s l m]
    cases x <;> cases y <;> simp <;> first | ring1 | linear_combination (-1 : R) * h0

theorem ev_zero (s : R) : ∀ l : List Bool, l.all (!·) = true → ev s l = 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [ev, h.1, ev_zero s l (by simpa using h.2)]

theorem ev_same (s : R) {l m : List Bool} (h : sameL l m = true) : ev s l = ev s m := by
  have := ev_zero s _ h
  rw [ev_add] at this
  exact CharTwo.add_eq_zero.1 this

theorem ev_mono (s : R) : ∀ k : ℕ, ev s (List.replicate k false ++ [true]) = s ^ k
  | 0 => by simp [ev]
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, ev, ev_mono s k]; simp [pow_succ']

theorem ev_monos (s : R) (ks : List ℕ) : ev s (monos ks) = (ks.map (s ^ ·)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← ev_mono, ← ev_add]; rfl

/-- The values of three polynomials. -/
def evV (s : R) (v : Vec) : Fin 3 → R := ![ev s v.1, ev s v.2.1, ev s v.2.2]

theorem evV_same (s : R) {v w : Vec} (h : sameV v w = true) : evV s v = evV s w := by
  simp only [sameV, Bool.and_eq_true] at h
  rw [evV, evV, ev_same s h.1.1, ev_same s h.1.2, ev_same s h.2]

variable (a : Rˣ)

theorem stepL_spec (x : Fin (4 - 1) × ℤˣ) (v : Vec) (i : Fin 3) :
    ((a⁻¹ : Rˣ) : R) ^ (if x.2 = 1 then 1 else 3) *
      ∑ j, mat a (sigma x.1 ^ (x.2 : ℤ)) i j * evV (((a⁻¹ : Rˣ) : R) ^ 2) v j =
    evV (((a⁻¹ : Rˣ) : R) ^ 2) (stepL x v) i := by
  have h0 := two_zero (R := R)
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have hδ := delta_two a
  obtain ⟨k, ε⟩ := x
  obtain ⟨p, q, r⟩ := v
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, zpow_one, mat_pos, hδ]
    generalize ((a⁻¹ : Rˣ) : R) = b at *
    fin_cases k <;> fin_cases i <;>
      simp [stepL, evV, ev_add, ev, mat3, Fin.sum_univ_three, Matrix.one_apply]
    all_goals
      generalize ev (b ^ 2) p = p
      generalize ev (b ^ 2) q = q
      generalize ev (b ^ 2) r = r
      first
        | linear_combination p * hab
        | linear_combination q * hab
        | linear_combination r * hab
        | linear_combination p * (a * b + 2) * hab + p * h0
        | linear_combination q * (a * b + 2) * hab + q * h0
        | linear_combination r * (a * b + 2) * hab + r * h0
  · have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    simp only [Units.val_neg, Units.val_one, zpow_neg_one, mat_neg, hδ, hne, if_false]
    generalize ((a⁻¹ : Rˣ) : R) = b at *
    fin_cases k <;> fin_cases i <;>
      simp [stepL, evV, ev_add, ev, mat3, Fin.sum_univ_three, Matrix.one_apply, hne]
    all_goals
      generalize ev (b ^ 2) p = p
      generalize ev (b ^ 2) q = q
      generalize ev (b ^ 2) r = r
      first
        | ring1
        | linear_combination (p * (b ^ 4 + (a * b) ^ 2 + a * b + 1) + b ^ 2 * q) * hab +
            p * b ^ 4 * h0
        | linear_combination (q * (b ^ 4 + (a * b) ^ 2 + a * b + 1) + b ^ 2 * (p + r)) * hab +
            q * b ^ 4 * h0
        | linear_combination (r * (b ^ 4 + (a * b) ^ 2 + a * b + 1) + b ^ 2 * q) * hab +
            r * b ^ 4 * h0

theorem runL_spec (w : BraidWord 4) (v : Vec) : ∀ i : Fin 3,
    ((a⁻¹ : Rˣ) : R) ^ scale w * ∑ j, mat a w.toBraid i j * evV (((a⁻¹ : Rˣ) : R) ^ 2) v j =
    evV (((a⁻¹ : Rˣ) : R) ^ 2) (runL w v) i := by
  induction w with
  | nil =>
    intro i
    rw [BraidWord.toBraid_nil, mat_one]
    simp [scale, runL, Matrix.one_apply]
  | cons x w ih =>
    intro i
    have h := stepL_spec a x (runL w v) i
    change _ = evV _ (stepL x (runL w v)) i
    rw [← h, BraidWord.toBraid_cons, mat_mul]
    have e : scale (x :: w) = (if x.2 = 1 then 1 else 3) + scale w := by simp [scale]
    rw [e, pow_add]
    simp only [← ih, Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-- The number `μ` of the braid `u`, as a polynomial in `A`: here `s = A⁻²`. -/
def muU : R := (a : R) ^ 14 + (a : R) ^ 6 + (a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 6

/-- **The lemma of the paper about `u`**: `u v = v`, `u cup_1 = cup_1 + α v` and
`u cup_2 = cup_2 + μ cup_1 + λ v`, with the values of `α`, `μ`, `λ` of the paper. -/
theorem mat_u : mat a uWord.toBraid * frame a = frame a * upper
    ((a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 8 + ((a⁻¹ : Rˣ) : R) ^ 16) (muU a)
    ((a : R) ^ 6 + (a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 6 +
      ((a⁻¹ : Rˣ) : R) ^ 14 + ((a⁻¹ : Rˣ) : R) ^ 22) := by
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have hδ := delta_two a
  have sv := runL_spec a uWord (monos [1], monos [0, 2], monos [3])
  have s1 := runL_spec a uWord (monos [0], [], [])
  have s2 := runL_spec a uWord ([], monos [0], [])
  rw [evV_same _ run_v] at sv
  rw [evV_same _ run_1] at s1
  rw [evV_same _ run_2] at s2
  rw [scale_u] at sv s1 s2
  have hu : ∀ (n : ℕ) {x y : R}, ((a⁻¹ : Rˣ) : R) ^ n * x = ((a⁻¹ : Rˣ) : R) ^ n * y → x = y := by
    intro n x y h
    exact ((a⁻¹).isUnit.pow n).mul_left_cancel h
  have v0 := sv 0; have v1 := sv 1; have v2 := sv 2
  have w0 := s1 0; have w1 := s1 1; have w2 := s1 2
  have x0 := s2 0; have x1 := s2 1; have x2 := s2 2
  clear sv s1 s2
  simp only [Fin.sum_univ_three, evV, ev_monos, ev, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_zero, add_zero,
    zero_add, pow_zero, mul_one, ← pow_mul, Nat.reduceMul] at v0 v1 v2 w0 w1 w2 x0 x1 x2
  rw [muU]
  generalize mat a uWord.toBraid = G at *
  rw [frame, hδ]
  generalize ((a⁻¹ : Rˣ) : R) = b at *
  have hd : b ^ 2 * ((a : R) ^ 2 + b ^ 2) = 1 + b ^ 4 := by
    linear_combination (a * b + 1) * hab
  have ha : b ^ 4 * ((a : R) ^ 4 + b ^ 4 + b ^ 8 + b ^ 16) = 1 + b ^ 8 + b ^ 12 + b ^ 20 := by
    linear_combination ((a * b) ^ 3 + (a * b) ^ 2 + a * b + 1) * hab
  have hm : b ^ 14 * ((a : R) ^ 14 + (a : R) ^ 6 + (a : R) ^ 2 + b ^ 6) =
      1 + b ^ 8 + b ^ 12 + b ^ 20 := by
    have e : ∀ k : ℕ, ((a : R) * b) ^ k = 1 := fun k => by rw [hab, one_pow]
    linear_combination e 14 + b ^ 8 * e 6 + b ^ 12 * e 2
  have hl : b ^ 6 * ((a : R) ^ 6 + (a : R) ^ 2 + b ^ 2 + b ^ 6 + b ^ 14 + b ^ 22) =
      1 + b ^ 4 + b ^ 8 + b ^ 12 + b ^ 20 + b ^ 28 := by
    have e : ∀ k : ℕ, ((a : R) * b) ^ k = 1 := fun k => by rw [hab, one_pow]
    linear_combination e 6 + b ^ 4 * e 2
  generalize (a : R) ^ 2 + b ^ 2 = d at *
  generalize (a : R) ^ 4 + b ^ 4 + b ^ 8 + b ^ 16 = α at *
  generalize (a : R) ^ 14 + (a : R) ^ 6 + (a : R) ^ 2 + b ^ 6 = μ at *
  generalize (a : R) ^ 6 + (a : R) ^ 2 + b ^ 2 + b ^ 6 + b ^ 14 + b ^ 22 = l at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_three]
  · refine hu 106 ?_
    linear_combination v0 + b ^ 104 * G 0 1 * hd
  · refine hu 104 ?_
    linear_combination w0 - b ^ 100 * ha
  · refine hu 104 ?_
    linear_combination x0 - b ^ 98 * hl - b ^ 90 * hm
  · refine hu 106 ?_
    linear_combination v1 + b ^ 104 * G 1 1 * hd - b ^ 104 * hd
  · refine hu 104 ?_
    linear_combination w1 - b ^ 98 * (b ^ 4 * α) * hd - b ^ 98 * (1 + b ^ 4) * ha
  · refine hu 104 ?_
    linear_combination x1 - b ^ 96 * (b ^ 6 * l) * hd - b ^ 96 * (1 + b ^ 4) * hl
  · refine hu 106 ?_
    linear_combination v2 + b ^ 104 * G 2 1 * hd
  · refine hu 104 ?_
    linear_combination w2 - b ^ 104 * ha
  · refine hu 104 ?_
    linear_combination x2 - b ^ 102 * hl

theorem uform_u : UForm a uWord.toBraid (muU a) := ⟨_, _, mat_u a⟩

end Eval

end PaperB
