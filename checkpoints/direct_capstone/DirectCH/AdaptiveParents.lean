import checkpoints.direct_capstone.DirectCH.AdaptiveFrame

/-! # Reverse estimates on the support of the multiplier

Restricting the parent set to positive multipliers retains its mass.
The common lower bound on their incoming weights is the larger of
two controls, one from their own row and one from the child.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def threshold (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  max c (theta D w i)

def reserve (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) (i : V) :=
  beta * holesAt D w i + holesAt D h i - threshold D w i

omit [Fintype V] [DecidableEq V] in
lemma retain (nn : ∀ i, 0 ≤ h i) (S : Finset V) (z : V → ℝ)
    (zero : ∀ i, h i = 0 → z i = 0) :
    (∑ i ∈ S.filter (fun i => 0 < h i), z i) = ∑ i ∈ S, z i := by
  apply sum_subset (filter_subset _ _)
  intro i hi miss
  exact zero i (le_antisymm (le_of_not_gt fun p => miss (mem_filter.mpr ⟨hi, p⟩)) (nn i))

namespace Frame
variable (P : Frame D w h)
include P

private lemma inside {j k : V} (jk : D j k) :
    holesAt D w j ≤
      (∑ i ∈ outN (revAdj D) j ∩ ((inN D k).filter fun y => 0 < h y), h i)
        + holesAt D h k := by
  have sub : inN D j ⊆ (inN D j ∩ inN D k) ∪ rowSet (linked D) k := by
    intro i hi
    by_cases t : D i k
    · exact mem_union_left _ (mem_inter.mpr ⟨hi, mem_inN.mpr t⟩)
    have ij := mem_inN.mp hi
    have gap : (i, k) ∈ gaps D := mem_gaps.mpr ⟨fun eq =>
      isQFree_asym (by decide) P.free ij (eq.symm ▸ jk), t, isQFree_no_tri le_rfl P.free ij jk⟩
    exact mem_union_right _ (row_mem.mpr (mem_filter.mpr ⟨mem_univ _,
      Or.inr (mem_second.mpr ⟨gap, j, mem_arrows.mpr ij, jk⟩)⟩))
  have le := sum_le_sum_of_subset_of_nonneg (f := h) sub (fun i _ _ => P.nn i)
  have dis : Disjoint (inN D j ∩ inN D k) (rowSet (linked D) k) := by
    refine disjoint_left.mpr fun i hi hk => ?_
    exact (mem_gaps.mp (linked_subset D (row_mem.mp hk))).2.2
      (mem_inN.mp (mem_inter.mp hi).2)
  rw [sum_union dis] at le
  have eq : outN (revAdj D) j ∩ ((inN D k).filter fun y => 0 < h y) =
      (inN D j ∩ inN D k).filter (fun y => 0 < h y) := by
    ext i
    simp only [mem_inter, mem_filter, and_assoc, show outN (revAdj D) j = inN D j from rfl]
  rw [eq, retain P.nn _ h (fun _ e => e), ← P.bill]
  exact le

private lemma lower {i j : V} (ip : 0 < h i) (ij : D i j) :
    threshold D w j ≤ holesAt D w i := by
  refine max_le (P.active_cost ip) ?_
  unfold theta
  linarith only [P.contact ip ij, P.pos j]

lemma reserve_nn (j) : 0 ≤ reserve D w h j := by
  let T := (inN D j).filter fun y => 0 < h y
  obtain ⟨i, hi, ip⟩ := P.parent j
  have ne : T.Nonempty := ⟨i, mem_filter.mpr ⟨hi, ip⟩⟩
  obtain ⟨k, hk, le⟩ := child_row (isQFree_revAdj P.free) P.nn beta_pos.le beta_lt beta_cubic T ne
  obtain ⟨e, kp⟩ := mem_filter.mp hk
  have edge := mem_inN.mp e
  have eq : (∑ y ∈ T, h y) = holesAt D w j :=
    (retain P.nn _ h (fun _ q => q)).trans (P.bill j)
  rw [eq] at le
  unfold reserve
  unfold T at le
  linarith only [P.inside edge, P.lower kp edge, le, mul_pos beta_pos kp]

theorem parent_variation (j) :
    (∑ i ∈ inN D j, h i * (holesAt D w i - threshold D w j)) ≤
      factor * holesAt D w j * reserve D w h j := by
  let T := (inN D j).filter fun y => 0 < h y
  let z := fun i => holesAt D w i - threshold D w j
  let f := threshold D w j - holesAt D h j
  have nn (i) (hi : i ∈ T) : 0 ≤ z i :=
    sub_nonneg.mpr (P.lower (mem_filter.mp hi).2 (mem_inN.mp (mem_filter.mp hi).1))
  have low (i) (hi : i ∈ T) : f + z i ≤ ∑ k ∈ outN (revAdj D) i ∩ T, h k := by
    have e := mem_inN.mp (mem_filter.mp hi).1
    unfold f z T
    linarith only [P.inside e]
  have b := subset_surplus (isQFree_revAdj P.free) T (fun _ hi => (mem_filter.mp hi).2) nn low
  have eq : (∑ y ∈ T, h y) = holesAt D w j :=
    (retain P.nn _ h (fun _ q => q)).trans (P.bill j)
  rw [eq, show beta * holesAt D w j - f = reserve D w h j by unfold f reserve; ring] at b
  rw [← retain P.nn (inN D j) (fun i => h i * (holesAt D w i - threshold D w j))
    (fun i e => by rw [e, zero_mul])]
  refine le_trans (sum_le_sum fun i _ => ?_) b
  unfold z
  nlinarith only [sq_nonneg (h i)]

theorem average_gap :
    (∑ i, h i * holesAt D w i) ≤
      c * (∑ i, h i) + factor * (∑ i, h i) * (beta * (∑ i, h i) - c) := by
  let T := univ.filter fun i => 0 < h i
  let z := fun i => holesAt D w i - c
  have nn (i) (hi : i ∈ T) : 0 ≤ z i := sub_nonneg.mpr (P.active_cost (mem_filter.mp hi).2)
  have low (i) (_ : i ∈ T) : c + z i ≤ ∑ k ∈ outN (revAdj D) i ∩ T, h k := by
    have eq : outN (revAdj D) i ∩ T = (inN D i).filter (fun k => 0 < h k) := by
      ext k
      rw [show outN (revAdj D) i = inN D i from rfl]
      simp [T]
    rw [eq, retain P.nn _ h (fun _ e => e)]
    change _ ≤ incomingAt D h i
    rw [P.bill]
    unfold z
    linarith
  have b := subset_surplus (isQFree_revAdj P.free) T (fun _ hi => (mem_filter.mp hi).2) nn low
  have eq : (∑ i ∈ T, h i) = ∑ i, h i := retain P.nn _ h (fun _ e => e)
  rw [eq] at b
  have le : (∑ i ∈ T, h i * z i) ≤ factor * (∑ i, h i) * (beta * (∑ i, h i) - c) :=
    le_trans (sum_le_sum fun i _ => by nlinarith only [sq_nonneg (h i)]) b
  unfold T at le
  rw [retain P.nn _ (fun i => h i * z i) (fun i e => by rw [e, zero_mul])] at le
  simp only [z, mul_sub, sum_sub_distrib, ← sum_mul] at le
  linarith only [le]

end Frame

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
