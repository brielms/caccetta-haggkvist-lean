import checkpoints.direct_capstone.DirectCH.WindowExit

/-! # A price supported on three ordered pairs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace TurnPairs
open Endpoint Window

abbrev Point := Fin 3 × Bool

/-- Seven partial matchings between ordered pairs. -/
def jump (m : Fin 7) (i j : Bool) : Bool :=
  match m.val with
  | 0 => false
  | 1 => !i && !j
  | 2 => i && !j
  | 3 => !i && j
  | 4 => i && j
  | 5 => i == j
  | _ => !(i == j)

def next (m : Fin 3 → Fin 7) (a b : Point) : Bool :=
  if a.1 = b.1 then !a.2 && b.2 else
    (a.1 + 1 == b.1) && jump (m a.1) a.2 b.2

/-- The price at the first point, with the same total on each pair. -/
def first (s : Fin 6) (j : Fin 3) : ℕ :=
  match s.val with
  | 0 => 0
  | 1 => if j = 0 then 5 else if j = 1 then 3 else 0
  | 2 => if j = 0 then 9 else if j = 1 then 1 else 3
  | 3 => if j = 0 then 15 else if j = 1 then 11 else 5
  | 4 => if j = 2 then 1 else 0
  | _ => if j = 0 then 0 else if j = 1 then 1 else 3

def total (s : Fin 6) : ℕ :=
  match s.val with
  | 0 => 1
  | 1 => 9
  | 2 => 25
  | 3 => 23
  | 4 => 3
  | _ => 9

def units (s : Fin 6) (r : Fin 3) (a : Point) : ℕ :=
  if a.2 then total s - first s (a.1 + r) else first s (a.1 + r)

def load (m : Fin 3 → Fin 7) (s : Fin 6) (r : Fin 3) (b : Point) : ℕ :=
  ∑ a, units s r a * ((if a = b then 1 else 0) + 3 * if next m a b then 1 else 0)

def triple (a b c : Fin 7) (i : Fin 3) : Fin 7 :=
  if i = 0 then a else if i = 1 then b else c

set_option maxHeartbeats 8000000 in
private theorem table : ∀ a b c : Fin 7,
    (∀ i j k : Bool, jump a i j = true → jump b j k = true → jump c k i = true → False) →
    ∃ s r, ∀ x, load (triple a b c) s r x ≤ 3 * total s := by
  decide +kernel

private theorem denom : ∀ s, 0 < total s := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem group : ∀ s r j,
    (∑ a : Point, if a.1 = j then units s r a else 0) = total s := by decide +kernel

private theorem mass : ∀ s r, ∑ a, units s r a = 3 * total s := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {v : Point → V} {m : Fin 3 → Fin 7}

/-- Only the six outgoing rows are constrained. External columns may
be hit by both vertices of one pair. -/
structure Chart (D : V → V → Prop) (v : Point → V) (m : Fin 3 → Fin 7) : Prop where
  inj : Function.Injective v
  inside : ∀ a b, D (v a) (v b) → next m a b = true
  match_edge : ∀ i x y, jump (m i) x y = true → D (v (i,x)) (v (i+1,y))
  outside : ∀ j, (∀ a, v a ≠ j) → ∃ i, ∀ a, D (v a) j → a.1 = i

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma Chart.choose (h : Chart D v m) (hf : IsQFree D 3) :
    ∃ s r, ∀ x, load m s r x ≤ 3 * total s := by
  have no (i j k : Bool) (a : jump (m 0) i j = true) (b : jump (m 1) j k = true)
      (c : jump (m 2) k i = true) : False :=
    isQFree_no_tri le_rfl hf (h.match_edge 0 _ _ a) (h.match_edge 1 _ _ b)
      (h.match_edge 2 _ _ c)
  have eq : triple (m 0) (m 1) (m 2) = m := by
    funext i
    fin_cases i <;> rfl
  simpa only [eq] using table _ _ _ no

omit [Fintype V] in
theorem Chart.integer (h : Chart D v m) (hf : IsQFree D 3) :
    ∃ p : Point → ℕ, 0 < ∑ a, p a ∧ ∀ j,
      (∑ a, p a * ((if v a = j then 1 else 0) + 3 * if D (v a) j then 1 else 0)) ≤ ∑ a, p a := by
  obtain ⟨s,r,ok⟩ := h.choose hf
  refine ⟨units s r,?_,fun j => ?_⟩
  · rw [mass]
    exact Nat.mul_pos (by decide) (denom s)
  rw [mass]
  by_cases hj : ∃ b, v b = j
  · obtain ⟨b,rfl⟩ := hj
    refine le_trans ?_ (ok b)
    apply sum_le_sum
    intro a _
    simp only [h.inj.eq_iff]
    apply Nat.mul_le_mul_left
    by_cases e : D (v a) (v b)
    · simp [e,h.inside a b e]
    simp [e]
  push Not at hj
  obtain ⟨i,hi⟩ := h.outside j hj
  rw [← group s r i,mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases e : D (v a) j
  · simp [hj a,e,hi a e,mul_comm]
  simp [hj a,e]

/-- Fixed total at most 75 after clearing the denominator. -/
theorem Chart.law (h : Chart D v m) (hf : IsQFree D 3) : Law D := by
  obtain ⟨p,pos,ok⟩ := h.integer hf
  let M : ℝ := ∑ a, (p a : ℝ)
  have mp : 0 < M := by unfold M; exact_mod_cast pos
  let y (a : Point) := (p a : ℝ) / M
  have nn (a : Point) : 0 ≤ y a := div_nonneg (Nat.cast_nonneg _) mp.le
  have one : ∑ a, y a = 1 := by simp only [y,← sum_div]; exact div_self mp.ne'
  have unit : ∑ i, marginal v y i = 1 := (marginal_sum v y).trans one
  refine ⟨marginal v y,marginal_nonneg v nn,unit,fun j => ?_⟩
  rw [← Donor.initial_sum unit, marginal_eval v y (fun i => Donor.initial D i j)]
  have r : (∑ a, (p a : ℝ) * ((if v a = j then 1 else 0) +
      3 * if D (v a) j then 1 else 0)) ≤ M := by unfold M; exact_mod_cast ok j
  have eq (a : Point) : y a * Donor.initial D (v a) j =
      ((p a : ℝ) - p a * ((if v a = j then 1 else 0) +
        3 * if D (v a) j then 1 else 0)) / M := by
    unfold y Donor.initial
    rw [div_mul_eq_mul_div]
    ring
  simp_rw [eq]
  rw [← sum_div,sum_sub_distrib]
  exact div_nonneg (sub_nonneg.mpr r) mp.le

theorem Chart.excludes [Nonempty V] (h : Chart D v m) (F : UnitLoads.ShiftFirst D 3) :
    False := by
  obtain ⟨w,pw,strict⟩ := F.strict
  obtain ⟨i,le⟩ := (h.law F.free).weighted (fun i => (pw i).le)
  exact (strict i).not_ge (by simpa using le)

end TurnPairs

end
end LeanCH.DirectCapstone.SquareLift
