import checkpoints.direct_capstone.DirectCH.AdaptiveParents

/-! # A second moment on the exits of a tight parent

The excess at a child leaves enough room to charge the other
children it misses. Giving half the price of a tie to each side
leaves an antisymmetric sum, which cancels over ordered pairs.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def tangent : ℝ := 3 / 8

omit [Fintype V] [DecidableEq V] in
private def score (D : V → V → Prop) [DecidableRel D] (i j : V) : ℝ :=
  if D i j then 0 else if D j i then 1 else 1 / 2

omit [Fintype V] [DecidableEq V] in
private lemma split_score (hf : IsQFree D 3) (i j) : score D i j + score D j i = 1 := by
  by_cases ij : D i j
  · simp [score, ij, isQFree_asym (by decide) hf ij]
  by_cases ji : D j i <;> norm_num [score, ij, ji]

omit [Fintype V] [DecidableEq V] in
private lemma total_score (hf : IsQFree D 3) (z : V → ℝ) (T : Finset V) :
    2 * (∑ i ∈ T, z i * ∑ j ∈ T, z j * score D i j) = (∑ i ∈ T, z i) ^ 2 := by
  rw [two_mul]
  conv_lhs =>
    rhs
    simp only [mul_sum]
    rw [sum_comm]
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linarith only [congrArg (fun t => z i * z j * t) (split_score hf i j)]

namespace Frame
variable (P : Frame D w h)
include P

private lemma missed (zp : ∀ i, 0 ≤ z i) (zw : ∀ i, z i ≤ w i)
    {k : V} (hk : 0 < h k) (hi : i ∈ outN D k) :
    (∑ j ∈ outN D k, z j * score D i j) ≤ holesAt D w k - theta D w i := by
  have comparison : (∑ j ∈ outN D k, z j * score D i j) +
      (∑ j ∈ outN D i ∩ outN D k, w j) + w i / 2 ≤ ∑ j ∈ outN D k, w j := by
    have add : w i / 2 = ∑ j ∈ outN D k, if i = j then w j / 2 else 0 := by simp [hi]
    have keep : outN D i ∩ outN D k = (outN D k).filter (fun j => D i j) := by
      ext j
      simp only [mem_inter, mem_filter, mem_outN, and_comm]
    rw [add, keep, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases e : i = j
    · subst j
      have no := isQFree_irrefl (by decide) P.free i
      simp only [score, no, ↓reduceIte]
      linarith only [zw i]
    simp only [score, e, ↓reduceIte]
    split_ifs <;> linarith only [zw j, zp j, P.wn j]
  have bound := leave_mass P.free P.wn (Subset.refl _) hi
  have imgs := image_le D P.wn k _ (Subset.refl _)
  have one := P.active k hk
  unfold theta exitsAt
  unfold exitsAt at one
  linarith only [bound, imgs, comparison, one]

private lemma square_row (zp : ∀ i, 0 ≤ z i) (zw : ∀ i, z i ≤ w i)
    {k : V} (hk : 0 < h k) :
    tangent * (∑ i ∈ outN D k, z i) - tangent ^ 2 / 2 ≤
      ∑ i ∈ outN D k, z i * (holesAt D w k - theta D w i) := by
  have s := sum_le_sum (s := outN D k) fun i hi =>
    mul_le_mul_of_nonneg_left (P.missed zp zw hk hi) (zp i)
  linarith only [s, total_score P.free z (outN D k),
    sq_nonneg ((∑ i ∈ outN D k, z i) - tangent)]

theorem weighted_moment (zp : ∀ i, 0 ≤ z i) (zw : ∀ i, z i ≤ w i) :
    tangent * (∑ i, z i * holesAt D w i) - tangent ^ 2 / 2 * (∑ i, h i) ≤
      ∑ i, z i * (∑ k ∈ inN D i, h k * (holesAt D w k - theta D w i)) := by
  have each (k : V) :
      tangent * (h k * ∑ i ∈ outN D k, z i) - tangent ^ 2 / 2 * h k ≤
      ∑ i ∈ outN D k, z i * (h k * (holesAt D w k - theta D w i)) := by
    rcases (P.nn k).eq_or_lt with eq | pos
    · simp [← eq]
    apply le_trans _ (le_of_eq (show
      h k * (∑ i ∈ outN D k, z i * (holesAt D w k - theta D w i)) = _ from by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _))
    linarith only [mul_le_mul_of_nonneg_left (P.square_row zp zw pos) pos.le]
  have le := sum_le_sum (s := univ) fun k _ => each k
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at le
  have eq : (∑ k, h k * ∑ i ∈ outN D k, z i) = ∑ i, z i * holesAt D w i := by
    simp_rw [← P.bill]
    simp only [outN, incomingAt, inN, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    split <;> simp [mul_comm]
  rw [eq] at le
  refine le.trans_eq ?_
  simp only [outN, inN, sum_filter, mul_sum, mul_ite, mul_zero]
  exact sum_comm

end Frame

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
