import Mathlib

/-!
# One contraction in a sum over choices of crossings

This file is pure algebra in a commutative ring `K`. A *letter* is a sign with two pairs. `P p` stands
for the pair `p`; two pairs with the same vector or the same form have the product `0`. The main result
`SS_R` computes the sum, over all choices of `k + 1` letters, of all ways to remove one vector and one
form. The result is `- (E_k · A + E_{k-1} · T)`, the shape of Theorem B of the paper.
-/

namespace JonesFitting

/-- A letter: its sign and its two pairs `f_1 ψ_1`, `f_2 ψ_2`. -/
structure Letter (V W : Type*) where
  s : ℤ
  p : V × W
  q : V × W

variable {V W K : Type*} [CommRing K]

section

variable (P : V × W → K) (w₀ w₁ : V × W → V × W → K) (d : K)

/-- `f_p ψ_r` for two pairs `p` and `r`. -/
def mixP (p r : V × W) : K := P (p.1, r.2)

/-- The sum, over the members `r` of a list, of `φ r` times the product of the other members. -/
def HP : List (V × W) → (V × W → K) → K
  | [], _ => 0
  | r :: L, φ => φ r * (L.map P).prod + P r * HP L φ

/-- All ways to remove one form `ψ_p` and one vector `f_q` from a product of pairs. The weight is
`d + w₀ p p` for `p = q`, and `- w₁ p q` or `- w₀ p q` if `p` stands before or after `q`. -/
def RP : List (V × W) → K
  | [] => 0
  | p :: L => (d + w₀ p p) * (L.map P).prod + P p * RP L -
      HP P L fun r => w₁ p r * mixP P p r + w₀ r p * mixP P r p

/-- The list of the pairs of a list of letters. -/
def flatL (S : List (Letter V W)) : List (V × W) := S.flatMap fun m => [m.p, m.q]

/-- The product of the pairs of a list of letters. -/
def qs (S : List (Letter V W)) : K := (S.map fun m => P m.p * P m.q).prod

theorem prod_flatL (S : List (Letter V W)) : ((flatL S).map P).prod = qs P S := by
  induction S with
  | nil => simp [flatL, qs]
  | cons m S ih =>
    have h : flatL (m :: S) = m.p :: m.q :: flatL S := by simp [flatL]
    rw [h]; simp only [List.map_cons, List.prod_cons, ih, qs]; ring

/-- The same as `HP` for letters. -/
def HL : List (Letter V W) → (Letter V W → K) → K
  | [], _ => 0
  | m :: S, φ => φ m * qs P S + (P m.p * P m.q) * HL S φ

/-- The contribution of a letter `m` and a later letter `m'`: the pairs of both, with one vector and one
form removed. -/
def crossP (m m' : Letter V W) : K :=
  P m.p * (P m'.p * (w₁ m.q m'.q * mixP P m.q m'.q + w₀ m'.q m.q * mixP P m'.q m.q) +
      P m'.q * (w₁ m.q m'.p * mixP P m.q m'.p + w₀ m'.p m.q * mixP P m'.p m.q)) +
    P m.q * (P m'.p * (w₁ m.p m'.q * mixP P m.p m'.q + w₀ m'.q m.p * mixP P m'.q m.p) +
      P m'.q * (w₁ m.p m'.p * mixP P m.p m'.p + w₀ m'.p m.p * mixP P m'.p m.p))

theorem HP_flatL (φ₁ φ₂ : V × W → K) (a b : K) (S : List (Letter V W)) :
    a * HP P (flatL S) φ₂ + b * HP P (flatL S) φ₁ =
      HL P S fun m => a * (P m.p * φ₂ m.q + P m.q * φ₂ m.p) +
        b * (P m.p * φ₁ m.q + P m.q * φ₁ m.p) := by
  induction S with
  | nil => simp [flatL, HP, HL]
  | cons m S ih =>
    have h : flatL (m :: S) = m.p :: m.q :: flatL S := by simp [flatL]
    rw [h]
    simp only [HP, HL, List.map_cons, List.prod_cons, prod_flatL]
    rw [← ih]; ring

/-- Removing one vector and one form from the pairs of a single letter. -/
def ownP (m : Letter V W) : K := RP P w₀ w₁ d [m.p, m.q]

theorem RP_flatL_cons (m : Letter V W) (S : List (Letter V W)) :
    RP P w₀ w₁ d (flatL (m :: S)) = ownP P w₀ w₁ d m * qs P S +
      (P m.p * P m.q) * RP P w₀ w₁ d (flatL S) - HL P S (crossP P w₀ w₁ m) := by
  have h : flatL (m :: S) = m.p :: m.q :: flatL S := by simp [flatL]
  have h1 := HP_flatL P (fun r => w₁ m.p r * mixP P m.p r + w₀ r m.p * mixP P r m.p)
    (fun r => w₁ m.q r * mixP P m.q r + w₀ r m.q * mixP P r m.q) (P m.p) (P m.q) S
  have h2 : (HL P S (crossP P w₀ w₁ m)) = _ := h1.symm
  rw [h2, h]
  simp only [RP, ownP, HP, List.map_cons, List.prod_cons, prod_flatL, List.map_nil, List.prod_nil]
  ring

/-- The product of all pairs of a list with the form `ψ_p` and the vector `f_q` removed: the pair `p` is
left out, and `f_p` takes the place of `f_q`. -/
def MP (L : List (V × W)) (p q : Fin L.length) : K :=
  ∏ r, if r = p then 1 else P ((if r = q then L.get p else L.get r).1, (L.get r).2)

/-- The weight of the removal of `ψ_p` and `f_q`. -/
def wt (L : List (V × W)) (p q : Fin L.length) : K :=
  if p = q then d + w₀ (L.get p) (L.get p) else
    -(if p < q then w₁ (L.get p) (L.get q) else w₀ (L.get p) (L.get q))

theorem prod_get (L : List (V × W)) : ∏ r : Fin L.length, P (L.get r) = (L.map P).prod := by
  rw [← List.prod_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp

theorem HP_eq (L : List (V × W)) (φ : V × W → K) :
    HP P L φ = ∑ q : Fin L.length, φ (L.get q) * ∏ r, if r = q then 1 else P (L.get r) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change _ = ∑ q : Fin (L.length + 1), _
    rw [HP, ih, Fin.sum_univ_succ]
    have h0 : (∏ r : Fin (L.length + 1), if r = 0 then 1 else P ((p :: L).get r)) =
        (L.map P).prod := by
      rw [Fin.prod_univ_succ, ← prod_get]; simp [Fin.succ_ne_zero]
    have h1 : ∀ q : Fin L.length, (∏ r : Fin (L.length + 1), if r = q.succ then 1 else
        P ((p :: L).get r)) = P p * ∏ r, if r = q then 1 else P (L.get r) := by
      intro q
      rw [Fin.prod_univ_succ]; simp [(Fin.succ_ne_zero q).symm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg _ h0.symm
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Eq.trans ?_ (congrArg _ (h1 q).symm)
      change _ = φ (L.get q) * _
      ring

/-- The recursive sum `RP` as a double sum over the removed form and the removed vector. -/
theorem RP_eq (L : List (V × W)) :
    RP P w₀ w₁ d L = ∑ p, ∑ q, wt w₀ w₁ d L p q * MP P L p q := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change _ = ∑ a : Fin (L.length + 1), ∑ b : Fin (L.length + 1), _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have e00 : MP P (p :: L) (0 : Fin (L.length + 1)) (0 : Fin (L.length + 1)) = (L.map P).prod := by
      change (∏ r : Fin (L.length + 1), _) = _
      rw [Fin.prod_univ_succ, ← prod_get]; simp [Fin.succ_ne_zero]
    have w00 : wt w₀ w₁ d (p :: L) (0 : Fin (L.length + 1)) (0 : Fin (L.length + 1)) =
        d + w₀ p p := ite_eq_left rfl
    have e0s : ∀ q : Fin L.length, MP P (p :: L) (0 : Fin (L.length + 1)) q.succ =
        mixP P p (L.get q) * ∏ r, if r = q then 1 else P (L.get r) := by
      intro q
      change (∏ r : Fin (L.length + 1), _) = _
      rw [Fin.prod_univ_succ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
        ← Finset.mul_prod_erase Finset.univ (fun r => if r = q then 1 else P (L.get r))
          (Finset.mem_univ q)]
      simp only [Fin.succ_ne_zero, ite_true, ite_false, one_mul, Fin.succ_inj]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      simp only [(Finset.mem_erase.1 hr).1, ite_false]; rfl
    have w0s : ∀ q : Fin L.length, wt w₀ w₁ d (p :: L) (0 : Fin (L.length + 1)) q.succ =
        -w₁ p (L.get q) := by
      intro q
      have h1 : (0 : Fin (L.length + 1)) ≠ q.succ := (Fin.succ_ne_zero q).symm
      exact (ite_eq_right h1).trans (congrArg _ (ite_eq_left (Fin.succ_pos q)))
    have es0 : ∀ q : Fin L.length, MP P (p :: L) q.succ (0 : Fin (L.length + 1)) =
        mixP P (L.get q) p * ∏ r, if r = q then 1 else P (L.get r) := by
      intro q
      change (∏ r : Fin (L.length + 1), _) = _
      rw [Fin.prod_univ_succ]
      simp only [(Fin.succ_ne_zero q).symm, Fin.succ_ne_zero, ite_true, ite_false, Fin.succ_inj]
      rfl
    have ws0 : ∀ q : Fin L.length, wt w₀ w₁ d (p :: L) q.succ (0 : Fin (L.length + 1)) =
        -w₀ (L.get q) p := by
      intro q
      exact (ite_eq_right (Fin.succ_ne_zero q)).trans
        (congrArg _ (ite_eq_right (Fin.not_lt_zero q.succ)))
    have ess : ∀ a b : Fin L.length, MP P (p :: L) a.succ b.succ = P p * MP P L a b := by
      intro a b
      change (∏ r : Fin (L.length + 1), _) = _
      rw [Fin.prod_univ_succ]
      simp only [(Fin.succ_ne_zero a).symm, (Fin.succ_ne_zero b).symm, ite_false, Fin.succ_inj]
      rfl
    have wss : ∀ a b : Fin L.length, wt w₀ w₁ d (p :: L) a.succ b.succ = wt w₀ w₁ d L a b := by
      intro a b
      change (if a.succ = b.succ then _ else -(if a.succ < b.succ then _ else _)) = _
      simp only [Fin.succ_inj, Fin.succ_lt_succ_iff]; rfl
    rw [e00, w00, RP, ih, HP_eq]
    simp only [Fin.sum_univ_succ (n := L.length), e0s, w0s, es0, ws0, ess, wss,
      Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have e1 : ∀ x : Fin L.length, -((w₁ p (L.get x) * mixP P p (L.get x) + w₀ (L.get x) p *
        mixP P (L.get x) p) * ∏ r, if r = x then 1 else P (L.get r)) =
        -w₁ p (L.get x) * (mixP P p (L.get x) * ∏ r, if r = x then 1 else P (L.get r)) +
        -w₀ (L.get x) p * (mixP P (L.get x) p * ∏ r, if r = x then 1 else P (L.get r)) :=
      fun x => by ring
    simp only [e1, Finset.sum_add_distrib, mul_left_comm (P p)]
    ring

/-! ### Sums over choices of letters -/

/-- The sum of `φ S`, with the product of the signs, over all choices `S` of `k` letters of a list. -/
def SS : List (Letter V W) → ℕ → (List (Letter V W) → K) → K
  | [], 0, φ => φ []
  | [], _ + 1, _ => 0
  | _ :: Λ, 0, φ => SS Λ 0 φ
  | m :: Λ, k + 1, φ => SS Λ (k + 1) φ + (m.s : K) * SS Λ k fun S => φ (m :: S)

theorem SS_zero (Λ : List (Letter V W)) (φ : List (Letter V W) → K) : SS Λ 0 φ = φ [] := by
  induction Λ with
  | nil => rfl
  | cons m Λ ih => rw [SS, ih]

theorem SS_add (Λ : List (Letter V W)) (k : ℕ) (φ φ' : List (Letter V W) → K) :
    SS Λ k (fun S => φ S + φ' S) = SS Λ k φ + SS Λ k φ' := by
  induction Λ generalizing k φ φ' with
  | nil => cases k <;> simp [SS]
  | cons m Λ ih =>
    cases k with
    | zero => simp only [SS, ih]
    | succ k => simp only [SS, ih]; ring

theorem SS_mul (Λ : List (Letter V W)) (k : ℕ) (a : K) (φ : List (Letter V W) → K) :
    SS Λ k (fun S => a * φ S) = a * SS Λ k φ := by
  induction Λ generalizing k φ with
  | nil => cases k <;> simp [SS]
  | cons m Λ ih =>
    cases k with
    | zero => simp only [SS, ih]
    | succ k => simp only [SS, ih]; ring

/-- The sum of the products of `k` letters: `Q ^ k / k!`. -/
def EP (Λ : List (Letter V W)) (k : ℕ) : K := SS Λ k (qs P)

/-- `Q ^ (k-1) / (k-1)!`, and `0` for `k = 0`. -/
def EP' (Λ : List (Letter V W)) : ℕ → K
  | 0 => 0
  | k + 1 => EP P Λ k

theorem EP'_zero (Λ : List (Letter V W)) : EP' P Λ 0 = 0 := rfl

theorem EP'_succ (Λ : List (Letter V W)) (k : ℕ) : EP' P Λ (k + 1) = EP P Λ k := rfl

theorem EP_cons (m : Letter V W) (Λ : List (Letter V W)) (k : ℕ) :
    EP P (m :: Λ) k = EP P Λ k + (m.s : K) * (P m.p * P m.q) * EP' P Λ k := by
  cases k with
  | zero => simp [EP, EP', SS]
  | succ k =>
    have : (fun S => qs P (m :: S)) = fun S => (P m.p * P m.q) * qs P S := by
      funext S; simp [qs]
    rw [EP, SS, this, SS_mul]; simp only [EP, EP']; ring

theorem SS_HL (Λ : List (Letter V W)) (ψ : Letter V W → K)
    (h : ∀ m ∈ Λ, P m.p * P m.q * ψ m = 0) (k : ℕ) :
    SS Λ k (fun S => HL P S ψ) = EP' P Λ k * (Λ.map fun m => (m.s : K) * ψ m).sum := by
  induction Λ generalizing k with
  | nil => cases k <;> simp [SS, HL, EP']
  | cons m Λ ih =>
    have ih' := ih fun m' hm' => h m' (by simp [hm'])
    have hm := h m (by simp)
    cases k with
    | zero => rw [SS_zero]; simp [HL, EP']
    | succ k =>
      have e : (fun S => HL P (m :: S) ψ) =
          fun S => ψ m * qs P S + (P m.p * P m.q) * HL P S ψ := rfl
      rw [SS, e, SS_add, SS_mul, SS_mul, ih', ih', List.map_cons, List.sum_cons]
      simp only [EP'_succ, EP_cons]
      rw [← EP]
      linear_combination (-(m.s : K) ^ 2 * EP' P Λ k) * hm

/-- The one-pair element: minus the sum of the contributions of the single letters. -/
def A₁ (Λ : List (Letter V W)) : K := (Λ.map fun m => -((m.s : K) * ownP P w₀ w₁ d m)).sum

/-- The three-pair element: the sum of the contributions of two different letters. -/
def T₁ : List (Letter V W) → K
  | [] => 0
  | m :: Λ => T₁ Λ + (m.s : K) * (Λ.map fun m' => (m'.s : K) * crossP P w₀ w₁ m m').sum

variable (h₁ : ∀ f ψ ψ', P (f, ψ) * P (f, ψ') = 0) (h₂ : ∀ f f' ψ, P (f, ψ) * P (f', ψ) = 0)

include h₁ in
theorem q_mul_own (m : Letter V W) : P m.p * P m.q * ownP P w₀ w₁ d m = 0 := by
  have e1 : P m.p * P m.p = 0 := h₁ m.p.1 m.p.2 m.p.2
  have e2 : P m.q * P m.q = 0 := h₁ m.q.1 m.q.2 m.q.2
  have e3 : P m.p * mixP P m.p m.q = 0 := h₁ m.p.1 m.p.2 m.q.2
  have e4 : P m.q * mixP P m.q m.p = 0 := h₁ m.q.1 m.q.2 m.p.2
  simp only [ownP, RP, HP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_zero, add_zero, sub_zero]
  linear_combination P m.p * (d + w₀ m.p m.p) * e2 + P m.q * (d + w₀ m.q m.q) * e1 -
    P m.q * w₁ m.p m.q * e3 - P m.p * w₀ m.q m.p * e4

include h₁ in
theorem q_mul_cross (m m' : Letter V W) : P m.p * P m.q * crossP P w₀ w₁ m m' = 0 := by
  have e1 : P m.p * P m.p = 0 := h₁ m.p.1 m.p.2 m.p.2
  have e2 : P m.q * P m.q = 0 := h₁ m.q.1 m.q.2 m.q.2
  rw [crossP]
  linear_combination
    (P m.q * (P m'.p * (w₁ m.q m'.q * mixP P m.q m'.q + w₀ m'.q m.q * mixP P m'.q m.q) +
      P m'.q * (w₁ m.q m'.p * mixP P m.q m'.p + w₀ m'.p m.q * mixP P m'.p m.q))) * e1 +
    (P m.p * (P m'.p * (w₁ m.p m'.q * mixP P m.p m'.q + w₀ m'.q m.p * mixP P m'.q m.p) +
      P m'.q * (w₁ m.p m'.p * mixP P m.p m'.p + w₀ m'.p m.p * mixP P m'.p m.p))) * e2

include h₁ in
theorem q'_mul_cross (m m' : Letter V W) : P m'.p * P m'.q * crossP P w₀ w₁ m m' = 0 := by
  have e1 : P m'.p * P m'.p = 0 := h₁ m'.p.1 m'.p.2 m'.p.2
  have e2 : P m'.q * P m'.q = 0 := h₁ m'.q.1 m'.q.2 m'.q.2
  rw [crossP]
  linear_combination
    (P m'.q * (P m.p * (w₁ m.q m'.q * mixP P m.q m'.q + w₀ m'.q m.q * mixP P m'.q m.q) +
      P m.q * (w₁ m.p m'.q * mixP P m.p m'.q + w₀ m'.q m.p * mixP P m'.q m.p))) * e1 +
    (P m'.p * (P m.p * (w₁ m.q m'.p * mixP P m.q m'.p + w₀ m'.p m.q * mixP P m'.p m.q) +
      P m.q * (w₁ m.p m'.p * mixP P m.p m'.p + w₀ m'.p m.p * mixP P m'.p m.p))) * e2

include h₁ in
/-- **The sum over all choices of `k` letters with one contraction.** -/
theorem SS_R (Λ : List (Letter V W)) (k : ℕ) :
    SS Λ k (fun S => RP P w₀ w₁ d (flatL S)) =
      -(EP' P Λ k * A₁ P w₀ w₁ d Λ + EP' P Λ (k - 1) * T₁ P w₀ w₁ Λ) := by
  induction Λ generalizing k with
  | nil => cases k <;> simp [SS, A₁, T₁, flatL, RP]
  | cons m Λ ih =>
    have hown := q_mul_own P w₀ w₁ d h₁ m
    have hc : P m.p * P m.q * (Λ.map fun m' => (m'.s : K) * crossP P w₀ w₁ m m').sum = 0 := by
      rw [← List.sum_map_mul_left]
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨m', -, rfl⟩ := List.mem_map.1 hz
      linear_combination (m'.s : K) * q_mul_cross P w₀ w₁ h₁ m m'
    cases k with
    | zero => rw [SS_zero]; simp [EP', flatL, RP]
    | succ k =>
      have e : (fun S => RP P w₀ w₁ d (flatL (m :: S))) = fun S =>
          (ownP P w₀ w₁ d m * qs P S + (P m.p * P m.q) * RP P w₀ w₁ d (flatL S)) +
            (-1) * HL P S (crossP P w₀ w₁ m) := by
        funext S; rw [RP_flatL_cons]; ring
      have hH := SS_HL P Λ (crossP P w₀ w₁ m) (fun m' _ => q'_mul_cross P w₀ w₁ h₁ m m') k
      rw [SS, e, SS_add, SS_add, SS_mul, SS_mul, SS_mul, hH, ih, ih, ← EP]
      simp only [A₁, T₁, List.map_cons, List.sum_cons, Nat.add_sub_cancel, EP'_succ, EP_cons]
      rw [← A₁]
      cases k with
      | zero =>
        simp only [EP'_zero, Nat.zero_sub]; ring
      | succ k =>
        simp only [EP'_succ, EP_cons, Nat.add_sub_cancel]
        linear_combination (-(m.s : K) ^ 2 * EP P Λ k) * hown +
          ((m.s : K) ^ 2 * EP' P Λ k) * hc

end

end JonesFitting
