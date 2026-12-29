import Weighted.StateSum
import TutteSandpile.Minor

/-!
# The graph of a closed braid projection

The projection has `n + 1` strands and one crossing at each height `m < k`, between the strands `i m`
and `i m + 1` (counted from `0`). The gaps are numbered from `0` (left of all strands) to `n + 1`. The
crossing `m` lies in the gap `i m + 1`, between the levels `m` (above) and `m + 1` (below). The first
factor of a word is the highest crossing. The gaps whose number has parity `c` are shaded.
-/

open Finset

namespace Weighted

variable {k n : ℕ}

/-- Two places of the picture lie in the same face: a gap goes through every crossing that lies in
another gap, and the upper end of every gap is joined to its lower end. -/
inductive Side (i : Fin k → Fin n) : Fin (n + 2) × Fin (k + 1) → Fin (n + 2) × Fin (k + 1) → Prop
  | strip (j : Fin (n + 2)) (m : Fin k) (h : (j : ℕ) ≠ i m + 1) : Side i (j, m.castSucc) (j, m.succ)
  | close (j : Fin (n + 2)) : Side i (j, 0) (j, Fin.last k)

/-- The faces of the projection. -/
def Face (i : Fin k → Fin n) : Type := Quot (Side i)

/-- The gap in which a face lies. -/
def gapOf {i : Fin k → Fin n} (f : Face i) : Fin (n + 2) :=
  Quot.lift (fun x : Fin (n + 2) × Fin (k + 1) => x.1) (by rintro _ _ (⟨j, m, h⟩ | ⟨j⟩) <;> rfl) f

/-- The vertices of the graph: the faces in the shaded gaps. -/
def Vert (i : Fin k → Fin n) (c : Bool) : Type := {f : Face i // (gapOf f : ℕ).bodd = c}

instance (i : Fin k → Fin n) : Finite (Face i) := inferInstanceAs (Finite (Quot (Side i)))
instance (i : Fin k → Fin n) (c : Bool) : Finite (Vert i c) :=
  inferInstanceAs (Finite {f : Face i // (gapOf f : ℕ).bodd = c})
noncomputable instance (i : Fin k → Fin n) (c : Bool) : Fintype (Vert i c) := Fintype.ofFinite _
noncomputable instance (i : Fin k → Fin n) (c : Bool) : DecidableEq (Vert i c) := Classical.decEq _

/-- The vertex at the place with gap `j` and level `m`. -/
def vtx (i : Fin k → Fin n) (c : Bool) (j m : ℕ) (hj : j < n + 2) (hm : m < k + 1)
    (hc : j.bodd = c) : Vert i c := ⟨Quot.mk _ (⟨j, hj⟩, ⟨m, hm⟩), hc⟩

theorem vtx_surj {i : Fin k → Fin n} {c : Bool} (v : Vert i c) :
    ∃ j m hj hm hc, v = vtx i c j m hj hm hc := by
  obtain ⟨f, hf⟩ := v
  induction f using Quot.ind with
  | mk x => exact ⟨x.1, x.2, x.1.2, x.2.2, hf, rfl⟩

section
variable (i : Fin k → Fin n) (c : Bool)

/-- One end of the edge of a crossing. If the gap of the crossing is shaded this is the face above
the crossing, else it is the face on the right. -/
def src (m : Fin k) : Vert i c :=
  if h : (i m + 1 : ℕ).bodd = c then vtx i c (i m + 1) m (by omega) (by omega) h
  else vtx i c (i m + 2) m (by omega) (by omega) (by
    rw [Nat.bodd_succ]; cases hb : (i m + 1 : ℕ).bodd <;> cases c <;> simp_all)

/-- The other end: the face below the crossing, or the face on the left. -/
def tgt (m : Fin k) : Vert i c :=
  if h : (i m + 1 : ℕ).bodd = c then vtx i c (i m + 1) (m + 1) (by omega) (by omega) h
  else vtx i c (i m) m (by omega) (by omega) (by
    rw [Nat.bodd_succ] at h; cases hb : (i m : ℕ).bodd <;> cases c <;> simp_all)

/-- The edges of the graph: one for every crossing. In a shaded gap it joins the faces above and
below the crossing, in an unshaded gap the faces on the left and on the right. -/
def edge (m : Fin k) : Sym2 (Vert i c) := s(src i c m, tgt i c m)
end

/-- A function on the places of the picture that depends only on the face. Only the arguments
`j < n + 2` and `m < k + 1` matter. -/
structure IsFace {T : Type*} (i : Fin k → Fin n) (q : ℕ → ℕ → T) : Prop where
  strip : ∀ m : Fin k, ∀ j < n + 2, j ≠ i m + 1 → q j m = q j (m + 1)
  close : ∀ j < n + 2, q j 0 = q j k

theorem IsFace.exists_fun {T : Type*} {i : Fin k → Fin n} {q : ℕ → ℕ → T} (h : IsFace i q) (c : Bool) :
    ∃ f : Vert i c → T, ∀ j m hj hm hc, f (vtx i c j m hj hm hc) = q j m := by
  refine ⟨fun v => Quot.lift (fun x : Fin (n + 2) × Fin (k + 1) => q x.1 x.2) ?_ v.1, ?_⟩
  · rintro _ _ (⟨j, m, hj⟩ | ⟨j⟩)
    · exact h.strip m j j.2 hj
    · exact h.close j j.2
  · intros; rfl

theorem vtx_strip (i : Fin k → Fin n) (c : Bool) (m : Fin k) (j : ℕ) (hj : j < n + 2)
    (h : j ≠ i m + 1) (hc : j.bodd = c) :
    vtx i c j m hj (by omega) hc = vtx i c j (m + 1) hj (by omega) hc :=
  Subtype.ext (Quot.sound (Side.strip ⟨j, hj⟩ m h))

theorem vtx_close (i : Fin k → Fin n) (c : Bool) (j : ℕ) (hj : j < n + 2) (hc : j.bodd = c) :
    vtx i c j 0 hj (by omega) hc = vtx i c j k hj (by omega) hc :=
  Subtype.ext (Quot.sound (Side.close ⟨j, hj⟩))

/-! ### Matrices acting on vectors with entries in a module -/

section
variable {R : Type*} [CommRing R] {U : Type*} [AddCommGroup U] [Module R U]

/-- A matrix over `R` acts on vectors with entries in an `R`-module. -/
def act {a b : Type*} [Fintype b] (N : Matrix a b R) (y : b → U) : a → U := fun s => ∑ l, N s l • y l

theorem act_mul {a b d : Type*} [Fintype b] [Fintype d] (N : Matrix a b R) (N' : Matrix b d R)
    (y : d → U) : act (N * N') y = act N (act N' y) := by
  funext s
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem act_one {a : Type*} [Fintype a] [DecidableEq a] (y : a → U) :
    act (1 : Matrix a a R) y = y := by
  funext s
  simp [act, Matrix.one_apply, ite_smul]

theorem act_sub {a b : Type*} [Fintype b] (N N' : Matrix a b R) (y : b → U) :
    act (N - N') y = act N y - act N' y := by
  funext s
  simp [act, sub_smul, Finset.sum_sub_distrib]

/-! ### Harmonic functions -/

/-- A function on the vertices, with values in a module, that is harmonic for the edge weights `w`,
written with test functions `χ`. -/
def Harmonic (i : Fin k → Fin n) (c : Bool) (w : Fin k → R) (φ : Vert i c → U) : Prop :=
  ∀ χ : Vert i c → R, ∑ m, (w m * (χ (src i c m) - χ (tgt i c m))) • (φ (src i c m) - φ (tgt i c m)) = 0

open TutteSandpile in
theorem act_lap (i : Fin k → Fin n) (c : Bool) (w : Fin k → R) (φ : Vert i c → U) (v : Vert i c) :
    act (lap (edge i c) w) φ v =
      ∑ m, (w m * d R (src i c) (tgt i c) m v) • (φ (src i c m) - φ (tgt i c m)) := by
  simp only [act]
  have h : ∀ u, lap (edge i c) w v u =
      ∑ m, w m * d R (src i c) (tgt i c) m v * d R (src i c) (tgt i c) m u := fun u =>
    lap_apply (ends := edge i c) (s := src i c) (t := tgt i c) (fun _ => rfl) w v u
  simp only [h, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [mul_smul, ← Finset.smul_sum]
  congr 2
  simp [d, sub_smul, ite_smul, Finset.sum_sub_distrib]

open TutteSandpile in
/-- Extension of a function by the value `0` at the root. -/
noncomputable def ext0 {V : Type*} [DecidableEq V] {r : V} (φ : {v // v ∉ ({r} : Finset V)} → U) (v : V) : U :=
  if h : v ∉ ({r} : Finset V) then φ ⟨v, h⟩ else 0

open TutteSandpile in
/-- The kernel of the reduced Laplacian consists of the harmonic functions that vanish at the root. -/
theorem redLap_iff (i : Fin k → Fin n) (c : Bool) (w : Fin k → R) (r : Vert i c)
    (φ : {v // v ∉ ({r} : Finset (Vert i c))} → U) :
    act (redLap (edge i c) w {r}) φ = 0 ↔ Harmonic i c w (ext0 φ) := by
  have hr : ext0 φ r = 0 := by simp [ext0]
  have h1 : ∀ v, act (redLap (edge i c) w {r}) φ v = act (lap (edge i c) w) (ext0 φ) v.1 := by
    intro v
    simp only [act, redLap, Matrix.submatrix_apply]
    rw [← Finset.sum_erase (a := r) univ (by rw [hr, smul_zero])]
    rw [Finset.sum_subtype (F := inferInstance) (univ.erase r)
      (p := fun u => u ∉ ({r} : Finset (Vert i c))) (by simp)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ext0, dite_eq_left u.2]
  constructor
  · intro h
    have h2 : ∀ v, v ≠ r → act (lap (edge i c) w) (ext0 φ) v = 0 := fun v hv => by
      have := congrFun h ⟨v, by simpa using hv⟩
      rwa [h1] at this
    have h3 : ∑ v, act (lap (edge i c) w) (ext0 φ) v = 0 := by
      simp only [act_lap]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      simp [d, Finset.sum_sub_distrib]
    have h4 : ∀ v, act (lap (edge i c) w) (ext0 φ) v = 0 := by
      intro v
      by_cases hv : v = r
      · rw [Finset.sum_eq_single r (fun u _ hu => h2 u hu) (by simp)] at h3
        rw [hv, h3]
      · exact h2 v hv
    intro χ
    have h5 : ∑ v, χ v • act (lap (edge i c) w) (ext0 φ) v = 0 := by simp [h4]
    rw [← h5]
    simp only [act_lap, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [mul_left_comm _ (w m), ← Finset.mul_sum]
    congr 1
    simp [d, mul_sub, Finset.sum_sub_distrib]
  · intro h
    funext v
    rw [h1, act_lap]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (h fun u => if u = v.1 then 1 else 0)
    simp only [d, eq_comm]

end

end Weighted
