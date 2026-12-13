import checkpoints.direct_capstone.DirectCH.PoolCredit

/-! # Summing real credits over all independent triples -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]


def totalOn (D : V → V → Prop) [DecidableRel D] (f : V → V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, if tri D x y z = 1 then f x y z else 0

lemma totalOn_rows (D : V → V → Prop) [DecidableRel D] (f : V → V → V → ℝ) :
    totalOn D f = ∑ x, ∑ y ∈ holes D x, ∑ z ∈ pool D x y, f x y z := by
  unfold totalOn
  refine sum_congr rfl fun x _ => ?_
  rw [← univ_inter (holes D x), ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ holes D x
  · rw [← univ_inter (pool D x y), ← filter_mem_eq_inter, sum_filter]
    simp [tri, h]
  simp [tri, h]

lemma next_pair {x y z : V} (h : y ∈ holes D x) (t : z ∈ pool D x y) :
    z ∈ holes D y ∧ x ∈ pool D y z := by
  have flip {u v : V} (g : v ∈ holes D u) : u ∈ holes D v := by
    obtain ⟨_, ne, a, b⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_univ _, ne.symm, b, a⟩
  exact ⟨(mem_inter.mp t).2, mem_inter.mpr ⟨flip h, flip (mem_inter.mp t).1⟩⟩

lemma totalOn_rot (D : V → V → Prop) [DecidableRel D] (f : V → V → V → ℝ) :
    totalOn D (fun x y z => f y z x) = totalOn D f := by
  have eq (x y z : V) : tri D x y z = tri D y z x := by
    have iff : y ∈ holes D x ∧ z ∈ pool D x y ↔ z ∈ holes D y ∧ x ∈ pool D y z := by
      refine ⟨fun h => next_pair h.1 h.2, fun h => ?_⟩
      have a := next_pair h.1 h.2
      exact next_pair a.1 a.2
    simp only [tri, iff]
  unfold totalOn
  conv_lhs =>
    arg 2; ext x; arg 2; ext y; arg 2; ext z
    rw [eq x y z]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def margin (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℝ :=
  credit D x y z + credit D y z x + credit D z x y - 5

theorem total_margin (hf : IsQFree D 3) :
    totalOn D (margin D) + 2 * triples D ≤ 6 * (forks D : ℝ) := by
  have s : totalOn D (credit D) ≤ triples D + 2 * (forks D : ℝ) := by
    rw [totalOn_rows, triples, forks]
    simp only [Nat.cast_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => credit_sum hf x y
  have r := totalOn_rot D (credit D)
  have t := totalOn_rot D (fun x y z => credit D y z x)
  have u : totalOn D (fun _ _ _ => 5) = 5 * (triples D : ℝ) := by
    rw [totalOn_rows, triples]
    simp only [sum_const, nsmul_eq_mul, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have sub (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x - y else 0) = (if p then x else 0) - (if p then y else 0) := by split <;> simp
  have add (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by split <;> simp
  simp only [totalOn, margin, sub, add, sum_add_distrib, sum_sub_distrib]
    at r t u s ⊢
  linarith only [r, t, u, s]

end
end LeanCH.DirectCapstone.Forks
