import checkpoints.direct_capstone.DirectCH.PathCubic

/-! # Exact first and second variations of the two price forms -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation.Price
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}

def part (w : V → ℝ) (Z : Finset V) (i : V) := if i ∈ Z then w i else 0

omit [Fintype V] in
lemma part_sum (w : V → ℝ) (Z S : Finset V) :
    (∑ i ∈ S, part w Z i) = ∑ i ∈ S ∩ Z, w i := by
  rw [← filter_mem_eq_inter, sum_filter]
  rfl

private lemma left (w z : V → ℝ) (X : Finset (V × V)) :
    crossMass z w X = ∑ i, z i * ∑ j ∈ rowSet X i, w j := by
  rw [crossMass, ← univ_inter X, ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp only [rowSet, sum_filter, mul_sum, mul_ite, mul_zero, mem_filter, mem_univ, true_and]

lemma part_left (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (Z : Finset V) :
    crossMass (part w Z) w (arrows D) = ∑ i ∈ Z, w i * ∑ j ∈ outN D i, w j := by
  rw [left, ← univ_inter Z, ← filter_mem_eq_inter, sum_filter]
  have row (i) : rowSet (arrows D) i = outN D i := by ext; simp [row_mem, mem_outN]
  simp [row, part, ite_mul]

lemma part_right (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (Z : Finset V) :
    crossMass w (part w Z) (arrows D) = ∑ i ∈ Z, w i * ∑ j ∈ inN D i, w j := by
  rw [crossMass, ← univ_inter (arrows _), ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type,
    sum_comm, ← univ_inter Z, ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ Z
  · simp [h, part, inN, sum_filter, mul_sum, mul_ite, mul_comm, mem_arrows]
  simp [h, part]

lemma part_gaps (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (Z : Finset V) :
    crossMass (part w Z) w (gaps D) = ∑ i ∈ Z, w i * ∑ j ∈ holes D i, w j := by
  rw [left, ← univ_inter Z, ← filter_mem_eq_inter, sum_filter]
  have row (i) : rowSet (gaps D) i = holes D i := by
    ext; simp [row_mem, holes, ne_comm]
  simp [row, part, ite_mul]

lemma gap_square (D : V → V → Prop) [DecidableRel D] (w z : V → ℝ) (a c : ℝ) :
    pairMass (fun i => a * w i + c * z i) (gaps D) =
      a ^ 2 * pairMass w (gaps D) + a * c * (2 * crossMass z w (gaps D)) +
        c ^ 2 * pairMass z (gaps D) := by
  have sym (i j) (e : (i,j) ∈ gaps D) : (j,i) ∈ gaps D := by
    obtain ⟨ne, no, back⟩ := mem_gaps.mp e
    exact mem_gaps.mpr ⟨ne.symm, back, no⟩
  have flip : crossMass w z (gaps D) = crossMass z w (gaps D) := by
    refine sum_bij (fun e _ => e.swap) (fun e he => sym _ _ he)
      (fun _ _ _ _ eq => Prod.swap_injective eq) ?_ (fun e _ => mul_comm _ _)
    exact fun e he => ⟨e.swap, sym _ _ he, Prod.swap_swap e⟩
  rw [show 2 * crossMass z w (gaps D) = crossMass w z (gaps D) + crossMass z w (gaps D)
      by rw [flip, two_mul]]
  unfold pairMass crossMass
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
lemma arc_right (D : V → V → Prop) [DecidableRel D] (w z : V → ℝ) (a c : ℝ) :
    crossMass w (fun i => a * w i + c * z i) (arrows D) =
      a * pairMass w (arrows D) + c * crossMass w z (arrows D) := by
  unfold pairMass crossMass
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
lemma arc_left (D : V → V → Prop) [DecidableRel D] (w z : V → ℝ) (t c : ℝ) :
    crossMass (fun i => 1 * w i + c * z i) (fun i => t * w i) (arrows D) =
      t * pairMass w (arrows D) + t * c * crossMass z w (arrows D) := by
  unfold pairMass crossMass
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma part_cap (D : V → V → Prop) [DecidableRel D] (nn : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (Z : Finset V) : pairMass (part w Z) (gaps D) ≤ 1 := by
  have n (i) : 0 ≤ part w Z i := by unfold part; split <;> simp [nn]
  have c (i) : part w Z i ≤ w i := by unfold part; split <;> simp [nn]
  have m : pairMass (part w Z) (gaps D) ≤ pairMass w (gaps D) :=
    sum_le_sum fun p _ => mul_le_mul (c _) (c _) (n _) (nn _)
  rw [gap_rows D w] at m
  refine m.trans ?_
  calc
    _ ≤ ∑ i, w i * ∑ j, w j := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)) (nn i)
    _ = 1 := by rw [← sum_mul, total, one_mul]

end
end LeanCH.DirectCapstone.PathPrune.Separation.Price
