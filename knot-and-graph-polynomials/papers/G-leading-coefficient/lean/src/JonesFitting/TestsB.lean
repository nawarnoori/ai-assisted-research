import JonesFitting.ExamplesB

/-!
# Numerical comparison of Theorem B with the state sum

These are tests, not proofs. `testB` evaluates the right side of Theorem B for a given splitting, with the definitions above and
with the sums over the choices of letters written out for nullity 1 and 3. -/

open Matrix Finset TauCeti Module

namespace JonesFitting

variable {n : ℕ}

/-- A vector that is stored as an array, so that the evaluation stays fast. -/
def ofArr (v : Array ℤ) : Fin (n + 1) → ℤ := fun i => v[(i : ℕ)]?.getD 0

def toArr (f : Fin (n + 1) → ℤ) : Array ℤ := (List.ofFn f).toArray

def ofArr₂ {k : ℕ} (v : Array (Array ℤ)) : Matrix (Fin k) (Fin k) ℤ :=
  of fun i j => ((v[(i : ℕ)]?.getD #[])[(j : ℕ)]?).getD 0

def toArr₂ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Array (Array ℤ) :=
  (List.ofFn fun i => (List.ofFn (M i)).toArray).toArray

/-- The list `letters w` with all vectors stored as arrays. -/
def tabLetters : BraidWord (n + 1) → List (ℤ × Array ℤ × Array ℤ × Array ℤ × Array ℤ)
  | [] => []
  | l :: w =>
    let m := firstLetter l
    (m.s, toArr m.p.1, toArr m.p.2, toArr m.q.1, toArr m.q.2) ::
      (tabLetters w).map fun (s, a, b, c, d) =>
        (s, toArr (letterMat l *ᵥ (ofArr a : Fin (n + 1) → ℤ)),
          toArr ((ofArr b : Fin (n + 1) → ℤ) ᵥ* letterInv l),
          toArr (letterMat l *ᵥ (ofArr c : Fin (n + 1) → ℤ)),
          toArr ((ofArr d : Fin (n + 1) → ℤ) ᵥ* letterInv l))

def tabBurau : BraidWord (n + 1) → Array (Array ℤ)
  | [] => toArr₂ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
  | l :: w => toArr₂ (letterMat l * (ofArr₂ (tabBurau w) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ))

def topVal {ν : ℕ} (κ y : Fin ν → Fin (n + 1) → ℤ) (L : List (Pair (n + 1))) : ℤ :=
  (of fun i j : Fin ν => κ i ⬝ᵥ (L.getD j 0).1).det * (of fun i j : Fin ν => (L.getD i 0).2 ⬝ᵥ y j).det

/-- The terms of `dA`: numbers and pairs. -/
def termsA (Λ : List (BLetter n)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) : List (ℤ × Pair (n + 1)) :=
  (List.finRange (n + 1)).map (fun k => (-d, (Pi.single k 1, Pi.single k 1))) ++
  Λ.flatMap fun m => [
    if m.s = 1 then (-d, (m.p.1 + m.q.1, m.q.2)) else (d, (m.p.1 + m.q.1, m.p.2)),
    (m.s * gVal B G m.q.1 m.p.2, (m.p.1, m.q.2)), (m.s * gVal B G m.p.1 m.q.2, (m.q.1, m.p.2)),
    (-m.s * gVal B G m.p.1 m.p.2, m.q), (-m.s * gVal B G m.q.1 m.q.2, m.p)]

/-- The terms of `dT`: numbers and lists of three pairs. -/
def termsT (Λ : List (BLetter n)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (G : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) : List (ℤ × List (Pair (n + 1))) :=
  Λ.zipIdx.flatMap fun (m, a) => Λ.zipIdx.flatMap fun (m', b) =>
    (List.finRange 2).flatMap fun α => (List.finRange 2).map fun γ =>
      (m.s * m'.s * ((if a < b then d * ((m.pr α).2 ⬝ᵥ (m'.pr γ).1) else 0) +
        gVal B G (m'.pr γ).1 (m.pr α).2),
        [((m.pr α).1, (m'.pr γ).2), m.pr (1 - α), m'.pr (1 - γ)])

/-- If the splitting is right, the value of `Top (Q ^ k · dA + k Q ^ (k-1) · dT)` for `k = 0, 1`, its two
parts, and, if `st` is true, the numbers `c_0, …, c_{k+1}` from the state sum. That program is valid only if
every strand meets a crossing. -/
def testB (k : ℕ) (w : BraidWord (n + 1)) (U V : Matrix (Fin n) (Fin n) ℤ) {r : ℕ}
    (C : Matrix (Fin r) (Fin r) ℤ) (hr : n = r + (2 * k + 1)) (st : Bool := true) : Bool × ℤ × ℤ × ℤ × List ℤ :=
  let e : Fin n ≃ Fin r ⊕ Fin (2 * k + 1) := (finCongr hr).trans finSumFinEquiv.symm
  let Λ : List (BLetter n) := (tabLetters w).map fun (s, a, b, c, d) => ⟨s, (ofArr a, ofArr b), (ofArr c, ofArr d)⟩
  let bb := tabBurau w
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := ofArr₂ bb
  let gg := toArr₂ (greenMat U V e C)
  let G : Matrix (Fin n) (Fin n) ℤ := ofArr₂ gg
  let N : Matrix (Fin n) (Fin n) ℤ := 1 - B.submatrix Fin.succ Fin.succ
  let ok := decide ((U * N * V).submatrix e.symm e.symm = fromBlocks C 0 0 0) &&
    decide (U.det.natAbs = 1) && decide (V.det.natAbs = 1)
  let κ := ext0 (leftVec U e)
  let y := ext0 (rightVec V e)
  let a := if k = 0 then ((termsA Λ B G C.det).map fun t => t.1 * topVal κ y [t.2]).sum else
    (Λ.map fun m => m.s * ((termsA Λ B G C.det).map fun t => t.1 * topVal κ y [m.p, m.q, t.2]).sum).sum
  let t := if k = 0 then 0 else ((termsT Λ B G C.det).map fun t => t.1 * topVal κ y t.2).sum
  (ok, a + t, a, t, if st then (expansion w).2.take (k + 2) else [])

#eval testB (n := 2) 0 [(0, -1), (1, 1), (0, -1), (1, 1), (1, 1), (0, 1), (1, -1), (0, 1)]
  (!![1, -2; -2, 5])
  (!![1, -2; 0, 1])
  (r := 1) (!![2]) rfl
#eval testB (n := 2) 0 [(1, 1), (0, 1), (1, 1), (0, 1), (0, 1), (1, -1), (0, -1)]
  (!![1, 0; -1, 1])
  (!![1, 1; 0, 1])
  (r := 1) (!![-3]) rfl
#eval testB (n := 2) 0 [(0, 1), (1, 1), (0, 1), (0, 1), (1, -1), (0, -1), (1, 1)]
  (!![1, 0; -1, 1])
  (!![1, 1; 0, 1])
  (r := 1) (!![-3]) rfl
#eval testB (n := 2) 0 [(1, 1), (0, -1), (1, 1), (0, -1), (1, 1), (0, 1)]
  (!![1, -1; -2, 3])
  (!![1, 2; 0, 1])
  (r := 1) (!![-2]) rfl
#eval testB (n := 4) 1 [(1, 1), (2, -1), (0, 1), (2, 1), (0, -1), (3, 1), (3, 1), (3, 1), (1, -1)]
  (!![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -1, 1])
  (!![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 1; 0, 0, 0, 1])
  (r := 1) (!![-3]) rfl
#eval testB (n := 4) 1 [(3, 1), (2, -1), (0, -1), (1, -1), (3, -1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1)]
  (!![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -1, 1])
  (!![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 1; 0, 0, 0, 1])
  (r := 1) (!![-2]) rfl
#eval testB (n := 4) 1 [(3, 1), (1, 1), (2, -1), (0, 1), (2, 1), (0, -1), (1, 1), (3, 1), (1, -1), (1, -1), (3, 1)]
  (!![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -1, 1])
  (!![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 1; 0, 0, 0, 1])
  (r := 1) (!![-3]) rfl
#eval testB (n := 4) 1 [(2, -1), (1, 1), (3, 1), (1, -1), (0, -1), (3, 1), (0, 1), (3, 1), (3, 1), (0, 1), (2, 1), (0, -1)]
  (!![0, 1, 0, 0; 1, 0, 0, 0; 0, -2, 1, 0; 0, -1, 0, 1])
  (!![0, 1, 0, 0; 1, 0, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1])
  (r := 1) (!![-4]) rfl
#eval testB (n := 4) 1 [(3, 1), (0, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, -1)]
  (!![1, 0, 0, 0; -1, 1, 0, 0; -2, 0, 1, 0; -1, 0, 0, 1])
  (!![1, 1, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])
  (r := 1) (!![2]) rfl
#eval testB (n := 3) 1 [(2, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (2, -1)]
  (!![1, 0, 0; 0, 1, 0; 0, 0, 1])
  (!![1, 0, 0; 0, 1, 0; 0, 0, 1])
  (r := 0) (0) rfl

/-! Two words from `ideas/leading-coefficient-2026-12-26/K1_special.txt` with nullity 3 and `Q = 0`, where only
the element `T` contributes. The independent program there found `c_2 = 25344` and `c_2 = -5184`. -/

#eval testB (n := 4) 1 [(0, -1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1),
    (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (2, -1), (1, -1),
    (3, -1), (0, 1), (2, 1), (3, -1), (3, -1), (2, -1), (0, 1), (1, 1), (0, 1),
    (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1),
    (2, 1), (3, 1), (3, 1), (2, -1), (0, -1), (3, 1), (1, 1), (2, 1), (1, -1),
    (0, -1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1),
    (1, -1), (0, -1), (2, -1), (1, -1), (3, -1), (0, 1), (2, 1), (3, -1), (3, -1),
    (2, -1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1),
    (1, -1), (0, -1), (1, -1), (0, -1), (2, 1), (3, 1), (3, 1), (2, -1), (2, 1),
    (0, 1), (1, 1), (0, 1), (0, 1), (1, -1), (0, -1), (2, -1)]
  (!![1, 0, 0, 0; -2, 1, 0, 0; -1, 0, 1, 0; 0, 0, 0, 1])
  (!![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])
  (r := 1) (!![-2]) rfl false
#eval testB (n := 4) 1 [(1, 1), (3, -1), (2, 1), (3, -1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1),
    (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, -1),
    (3, 1), (1, -1), (0, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (0, 1),
    (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1),
    (2, -1), (1, -1), (2, -1), (0, -1), (1, 1), (3, -1), (2, 1), (3, -1), (1, -1),
    (0, -1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1),
    (1, -1), (0, -1), (3, 1), (2, -1), (3, 1), (1, -1), (0, 1), (2, 1), (1, 1),
    (2, 1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1), (1, -1), (0, -1),
    (1, -1), (0, -1), (1, -1), (0, -1), (2, -1), (1, -1), (2, -1), (0, -1), (3, 1),
    (0, 1), (1, -1), (0, 1), (0, 1), (0, 1), (1, 1), (0, -1), (3, -1)]
  (!![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])
  (!![0, 1, 0, 0; 1, 3, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])
  (r := 1) (!![-3]) rfl false

end JonesFitting
