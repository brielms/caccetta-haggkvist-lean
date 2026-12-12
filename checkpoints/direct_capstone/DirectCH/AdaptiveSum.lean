import checkpoints.direct_capstone.DirectCH.AdaptiveScalar

/-! # Summing the row gains and accounting for the parent costs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def residual (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) (i : V) :=
  beta * holesAt D w i + holesAt D h i - theta D w i

def fluctuation (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) (i : V) :=
  ∑ k ∈ inN D i, h k * (holesAt D w k - theta D w i)

def bonus (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  pick (theta D w i) (incomingAt D w i) (holesAt D w i)

lemma multiplier_nn : 0 ≤ multiplier := by norm_num [multiplier]

namespace Frame
variable (P : Frame D w h)
include P

lemma parent_upper (i : V) :
    fluctuation D w h i ≤ factor * holesAt D w i * reserve D w h i +
      holesAt D w i * (max c (theta D w i) - theta D w i) := by
  have eq : fluctuation D w h i =
      (∑ k ∈ inN D i, h k * (holesAt D w k - threshold D w i)) +
        incomingAt D h i * (threshold D w i - theta D w i) := by
    rw [fluctuation, incomingAt, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq, P.bill]
  exact add_le_add (P.parent_variation i) le_rfl

lemma incoming_upper (i : V) :
    incomingAt D w i ≤ (∑ j, w j) - 1 - theta D w i - w i / 2 - holesAt D w i := by
  have sub : rowSet (linked D) i ⊆ SeymourCuts.holes D i := by
    intro j hj
    obtain ⟨d, m, n⟩ := mem_gaps.mp (linked_subset D (row_mem.mp hj))
    exact mem_filter.mpr ⟨mem_univ _, d.symm, m, n⟩
  have le := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun j _ _ => P.wn j)
  unfold incomingAt theta exitsAt holesAt
  linarith only [le, SeymourCuts.mass P.free w i]

theorem lower_row [Nonempty V] (i : V) :
    c * (incomingAt D w i - c * holesAt D w i) -
      barrier (∑ j, w j) * residual D w h i +
      shift * (holesAt D w i - residual D w h i) +
      multiplier * (part (theta D w i) * fluctuation D w h i -
        tangent * part (theta D w i) * holesAt D w i) ≤
      gain (bonus D w i) (incomingAt D w i) (holesAt D w i) := by
  have ts : w i / 2 ≤ theta D w i := by unfold theta; linarith only [P.floor i]
  have floor : c - beta * (theta D w i - w i / 2) ≤ holesAt D w i := by
    unfold theta c
    linarith only [P.child i]
  have up : reserve D w h i ≤ 5 / 2 - c * holesAt D w i - c := by
    have t : c ≤ threshold D w i := le_max_left _ _
    unfold reserve c
    unfold c at t
    linarith only [t, P.upper i, P.small]
  have eq : residual D w h i = reserve D w h i + max c (theta D w i) - theta D w i := by
    unfold residual reserve threshold
    ring
  refine le_trans ?_ (row_gain P.large_mass (P.wn i) ts floor (P.incoming_upper i)
    (P.reserve_nn i) up eq (P.paid i).le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left (P.parent_upper i) (part_nn (P.theta_pos i))) le_rfl) multiplier_nn)

theorem lower_sum [Nonempty V] :
    c * (pairMass w (arrows D) - c * ∑ i, h i) -
      barrier (∑ j, w j) * (∑ i, w i * residual D w h i) +
      shift * ((∑ i, h i) - ∑ i, w i * residual D w h i) -
      multiplier * (tangent ^ 2 / 2 * ∑ i, h i) ≤
      ∑ i, w i * gain (bonus D w i) (incomingAt D w i) (holesAt D w i) := by
  let z := fun i => w i * part (theta D w i)
  have zp (i) : 0 ≤ z i := mul_nonneg (P.wn i) (part_nn (P.theta_pos i))
  have zw (i) : z i ≤ w i := mul_le_of_le_one_right (P.wn i) (part_le _)
  have moment := P.weighted_moment zp zw
  have value : (∑ i, h i) = ∑ i, w i * holesAt D w i := P.total.trans (linked_self D w).symm
  let sumG := ∑ i, w i * holesAt D w i
  have bill : c * (pairMass w (arrows D) - c * sumG) -
      barrier (∑ j, w j) * (∑ i, w i * residual D w h i) +
      shift * (sumG - ∑ i, w i * residual D w h i) +
      multiplier * ((∑ i, z i * fluctuation D w h i) - tangent * ∑ i, z i * holesAt D w i) ≤
      ∑ i, w i * gain (bonus D w i) (incomingAt D w i) (holesAt D w i) := by
    rw [← incoming_self]
    unfold sumG
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold z
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (P.lower_row i) (P.wn i))
  change (∑ i, h i) = sumG at value
  rw [← value] at bill
  change _ ≤ ∑ i, z i * fluctuation D w h i at moment
  linarith only [bill, mul_le_mul_of_nonneg_left moment multiplier_nn]

theorem contradiction [Nonempty V] : False := by
  let X := ∑ i, w i * residual D w h i
  let B := ∑ i, h i * holesAt D w i
  let G := ∑ i, h i
  have x : X ≤ B + beta * G + (∑ i, w i) - pairMass w (arrows D) := by
    have f := linked_flip D w h
    have v := (linked_self D w).trans P.total.symm
    have a := arc_rows D w
    have eq : X = beta * (∑ i, w i * holesAt D w i) + (∑ i, w i * holesAt D h i) +
        (∑ i, w i) - (∑ i, w i * ∑ j ∈ outN D i, w j) - (∑ i, w i ^ 2) / 2 := by
      unfold X
      simp only [mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]
      unfold residual theta exitsAt
      ring
    have nn := sum_nonneg (s := univ) fun i _ => sq_nonneg (w i)
    unfold B G
    linarith only [congrArg (fun t => beta * t) v, f, a, nn, eq]
  have room : c * (∑ i, w i) ≤ B + beta * G := by
    have eq := (linked_self D w).trans P.total.symm
    unfold B G
    rw [← eq, ← linked_flip, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have low : c ≤ holesAt D h i + beta * holesAt D w i := by
      have nn := P.reserve_nn i
      unfold reserve threshold at nn
      linarith only [nn, le_max_left c (theta D w i)]
    linarith only [mul_le_mul_of_nonneg_left low (P.wn i)]
  have ok (i : V) : 0 ≤ bonus D w i ∧ bonus D w i ≤ c ∧ bonus D w i ≤ theta D w i := by
    unfold bonus pick
    split
    · exact ⟨le_rfl, c_pos.le, P.theta_pos i⟩
    exact ⟨le_min c_pos.le (P.theta_pos i), min_le_left _ _, min_le_right _ _⟩
  have paid := P.price_bound (fun i => (ok i).1) (fun i => (ok i).2.1) (fun i => (ok i).2.2)
  exact incompatible P.large_mass (sum_nonneg fun i _ => P.nn i) P.small P.small_arcs
    P.average_gap room x (le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left P.lower_sum (by have := step_pos; positivity))) paid)

end Frame

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
