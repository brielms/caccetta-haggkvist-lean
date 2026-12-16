import checkpoints.direct_capstone.DirectCH.LoadSquares

/-! # Paying for repetitions by a local inequality on each source group -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {w m : V → ℝ} {S : Finset V}
    {p : V → I} {e : V → Finset V} {h : I → ℝ}

def score (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) (i : V) :=
  w i + 3 * ∑ j ∈ S, if D i j then w j else 0

def gap (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) (i : V) :=
  w i + 3 * ∑ j ∈ S, if j ≠ i ∧ ¬D i j ∧ ¬D j i then w j else 0

def dot (w : V → ℝ) (S : Finset V) (v : V → ℝ) := ∑ i ∈ S, w i * v i

def Q (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) :=
  dot w S (gap D w S)

def Local (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) (m : V → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i = j ∨ D i j → m i ≤ score D w S j

def Average (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) :=
  ∀ m, Local D w S m → dot w S (score D w S) + dot w S m ≤ 2 * (∑ i ∈ S, w i) ^ 2

def Square (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) :=
  ∀ t : ℝ, 0 ≤ t → (∀ i ∈ S, t ≤ score D w S i) → t ^ 2 ≤ Q D w S

def group (S : Finset V) (p : V → I) (a : I) := S.filter fun i => p i = a

def mass (w : V → ℝ) (S : Finset V) (p : V → I) (a : I) :=
  ∑ i ∈ group S p a, w i

def charge (w : V → ℝ) (e : V → Finset V) (i : V) := 3 * ∑ k ∈ e i, w k

/-- A charged nonneighbor must be outside the source group. It cannot be
a successor of any local comparison row in that group. -/
structure Safe (D : V → V → Prop) (S : Finset V) (p : V → I) (e : V → Finset V) : Prop where
  away : ∀ i ∈ S, ∀ k ∈ e i, k ∈ S ∧ p k ≠ p i ∧ ¬D k i
  avoid : ∀ i ∈ S, ∀ j ∈ S, i = j ∨ D i j → p j = p i → ∀ k ∈ e i, ¬D j k

theorem energy (hf : IsQFree D 3) (S : Finset V) (w : V → ℝ) :
    2 * dot w S (score D w S) + Q D w S = 3 * (∑ i ∈ S, w i) ^ 2 := by
  have balance : dot w S (score D w S) = dot w S (score (fun i j => D j i) w S) := by
    simp only [dot, score, mul_add, sum_add_distrib, mul_left_comm _ (3 : ℝ),
      ← mul_sum]
    congr 2
    simp only [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  rw [two_mul]
  conv_lhs => lhs; rhs; rw [balance]
  unfold Q dot
  rw [← sum_add_distrib, ← sum_add_distrib, sq, mul_left_comm, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have self : w i = ∑ j ∈ S, if j = i then w j else 0 := by simp [hi]
  rw [← mul_add, ← mul_add]
  congr 1
  unfold score gap
  rw [self]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : j = i
  · subst j
    simp [isQFree_irrefl (by decide : 1 ≤ 3) hf i]
    ring
  by_cases a : D i j
  · simp [eq,a,isQFree_asym (by decide : 2 ≤ 3) hf a]
  by_cases b : D j i <;> simp [eq,a,b]

omit [Fintype I] in
private theorem compare (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    (safe : Safe D S p e) {a : I} {i j : V}
    (hi : i ∈ group S p a) (hj : j ∈ group S p a) (link : i = j ∨ D i j) :
    score D w S j - score D w (group S p a) j + charge w e i ≤
      score D w S i - score D w (group S p a) i +
      (gap D w S i - gap D w (group S p a) i) := by
  obtain ⟨si, ei⟩ := mem_filter.mp hi
  obtain ⟨sj, ej⟩ := mem_filter.mp hj
  have sub : e i ⊆ S := fun k hk => (safe.away i si k hk).1
  have eq : (∑ k ∈ e i, w k) = ∑ k ∈ S, if k ∈ e i then w k else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
  simp only [score, gap, charge, group, sum_filter, eq, add_sub_add_left_eq_sub,
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have nn := nw k
  by_cases y : k ∈ e i
  · obtain ⟨_,diff,nk⟩ := safe.away i si k y
    have ik := safe.avoid i si i si (Or.inl rfl) rfl k y
    have jk := safe.avoid i si j sj link (ej.trans ei.symm) k y
    have ne : k ≠ i := fun g => diff (congrArg p g)
    simp [y,ne,nk,ik,jk,(show p k ≠ a by rwa [← ei])]
  by_cases b : p k = a
  · simp [y,b]
  by_cases ik : D i k
  · simp [y,b,ik]
    split <;> linarith
  by_cases jk : D j k
  · have ji := link.resolve_left fun e => ik (e.symm ▸ jk)
    have ki : ¬D k i := isQFree_no_tri le_rfl hf ji jk
    have ne : k ≠ i := fun g => b ((congrArg p g).trans ei)
    simp [y,b,jk,ki,ne,ik]
  simp [y,b,jk,ik]
  split <;> linarith

omit [Fintype I] in
private theorem source (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    (safe : Safe D S p e) (rows : Local D w S m) (a : I)
    (child : Average D w (group S p a)) :
    (mass w S p a) ^ 2 ≤ ∑ i ∈ group S p a, w i *
      (gap D w S i - charge w e i + (score D w S i - m i)) := by
  let P := group S p a
  let u i := m i - (score D w S i - score D w P i +
    (gap D w S i - gap D w P i) - charge w e i)
  have small : Local D w P u := by
    intro i hi j hj arc
    have old := rows i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 arc
    have le := compare hf nw safe hi hj arc
    unfold u P
    linarith only [old, le]
  have eq : (∑ i ∈ group S p a, w i *
      (gap D w S i - charge w e i + (score D w S i - m i))) =
      Q D w P + dot w P (score D w P) - dot w P u := by
    unfold Q dot
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [u]; ring
  rw [eq]
  change (∑ i ∈ P, w i) ^ 2 ≤ _
  linarith only [child u small, energy hf P w]

omit [DecidableEq V] in
theorem group_total (S : Finset V) (p : V → I) (w : V → ℝ) :
    ∑ a, mass w S p a = ∑ i ∈ S, w i :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) w

/-- The two inputs are local averages on the source groups and a squared
price budget on the targets. Neither involves the global load minimum. -/
theorem Safe.accounts (safe : Safe D S p e) (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    (rows : Local D w S m) (children : ∀ a, Average D w (group S p a))
    {y : V → ℝ} (spend : dot w S y ≤ dot w S (charge w e))
    (price : ∀ i ∈ S, m i ≤ h (p i) + y i)
    (cap : (∑ a, (h a) ^ 2) ≤ Q D w S - dot w S y) :
    Accounts (mass w S p) h (∑ i ∈ S, w i) (Q D w S) (dot w S y)
      (dot w S (score D w S)) (dot w S m) := by
  refine ⟨group_total S p w, ?_, cap, ?_, energy hf S w⟩
  · apply (sum_le_sum (fun a _ => source hf nw safe rows a (children a))).trans
    rw [show (∑ a, ∑ i ∈ group S p a, w i *
        (gap D w S i - charge w e i + (score D w S i - m i))) =
        ∑ i ∈ S, w i * (gap D w S i - charge w e i + (score D w S i - m i)) from
      group_total S p (fun i => w i * (gap D w S i - charge w e i + (score D w S i - m i)))]
    unfold dot at spend
    simp only [Q, dot, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    linarith only [spend]
  have eq : (∑ a, mass w S p a * h a) = ∑ i ∈ S, w i * h (p i) := by
    rw [← group_total S p (fun i => w i * h (p i))]
    unfold mass
    exact sum_congr rfl fun a _ => by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp only [(mem_filter.mp hi).2]
  rw [eq]
  unfold dot
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => by
    linarith only [mul_le_mul_of_nonneg_left (price i hi) (nw i)]

omit [DecidableEq V] in
theorem dot_const (S : Finset V) (w : V → ℝ) (t : ℝ) :
    dot w S (fun _ => t) = (∑ i ∈ S, w i) * t := (sum_mul ..).symm

omit [DecidableEq V] in
theorem local_const {t : ℝ} (lo : ∀ i ∈ S, t ≤ score D w S i) :
    Local D w S (fun _ => t) := fun _ _ j hj _ => lo j hj

omit [DecidableEq V] in
theorem dot_floor {t : ℝ} (wp : ∀ i, 0 < w i) (lo : ∀ i ∈ S, t ≤ score D w S i) :
    (∑ i ∈ S, w i) * t ≤ dot w S (score D w S) := by
  rw [← dot_const]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (lo i hi) (wp i).le

omit [DecidableEq V] in
theorem Average.bound (avg : Average D w S) (wp : ∀ i, 0 < w i) (ne : S.Nonempty)
    {t : ℝ} (lo : ∀ i ∈ S, t ≤ score D w S i) : t ≤ ∑ i ∈ S, w i := by
  have h := avg _ (local_const lo)
  rw [dot_const] at h
  exact le_of_mul_le_mul_left (by linarith only [h, dot_floor wp lo])
    (sum_pos (fun i _ => wp i) ne)

end
end LeanCH.DirectCapstone.LoadCollision
