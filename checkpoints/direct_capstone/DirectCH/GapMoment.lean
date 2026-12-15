import checkpoints.direct_capstone.DirectCH.GapRebate

/-! # The second moment of the unmatched counts at arbitrary order -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


namespace MatchCost

variable {g : V → V → ℝ} {i j : V} {e : V → ℕ}

private lemma high_eq (D : V → V → Prop) [DecidableRel D] :
    (∑ i, high D i) + ((lowRows D).card : ℝ) = Fintype.card V := by
  rw [show ((lowRows D).card : ℝ) = ∑ _i ∈ lowRows D, (1 : ℝ) by simp,
    lowRows,sum_filter,← sum_add_distrib]
  calc
    _ = ∑ _i : V, (1 : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      unfold high mismatch
      simp only [Nat.sub_eq_zero_iff_le]
      split <;> norm_num
    _ = _ := by simp

private lemma exact_order (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) : excess1 D = Fintype.card V := by
  rw [excess1,excess hf]
  have eq : (Fintype.card V : ℝ) = 3 * r := by exact_mod_cast size
  simp only [reg,sum_const,nsmul_eq_mul,mul_one,one_mul,card_univ,eq]
  ring

/-- The allocation inequality charges the overlap. Both directions
of the hinge inequality are needed, even though the hypothesis on
the number of missed matches concerns outgoing neighborhoods alone. -/
theorem boundary (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V = 3 * r) (miss : shortfalls D e) :
    6960 * Fintype.card V + 3040 * (lowRows D).card ≤
      6854 * (∑ i, e i) + 100 * ∑ i, e i ^ 2 := by
  obtain ⟨h,H⟩ := prices D (arrows D) (gaps D) (fun _ => one_pos) (fun _ => zero_le_one)
  obtain ⟨g,G⟩ := prices (revAdj D) (arrows (revAdj D)) (gaps (revAdj D))
    (fun _ => one_pos) (fun _ => zero_le_one)
  have meet_lb := overlap hf H G
  have paid := hinge hf H G
  rw [exact_order hf reg size] at meet_lb paid
  have fwd := sum_le_sum (s := univ) (fun i _ => max_loss H miss i)
  have rev := sum_le_sum (s := univ) (fun i _ => reverse_min hf reg size G i)
  have cap := priced_meet hf reg size H G miss
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at fwd rev cap
  have main : 6960 * (Fintype.card V : ℝ) + 3040 * ((lowRows D).card : ℝ) ≤
      6854 * (∑ i, (e i : ℝ)) + 100 * ∑ i, (e i : ℝ) ^ 2 := by
    linarith only [high_eq D,meet_lb,paid,fwd,rev,cap]
  exact_mod_cast main

/-- For orders strictly below 3r the earlier first-moment inequality
is already sufficient. -/
theorem moment (hf : IsQFree D 3) (reg : ∀ i, (outN D i).card = r)
    (size : Fintype.card V ≤ 3 * r) (miss : shortfalls D e) :
    6960 * Fintype.card V + 3040 * (lowRows D).card ≤
      6854 * (∑ i, e i) + 100 * ∑ i, e i ^ 2 := by
  rcases size.eq_or_lt with eq|lt
  · exact boundary hf reg eq miss
  have a := adjusted hf reg size miss (by decide) (by decide) (common hf reg)
  have two : 2 ≤ 1 + 3 * r - Fintype.card V := by omega
  have b := (Nat.mul_le_mul_left _ two).trans a
  omega

end MatchCost

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

namespace LeanCH.DirectCapstone
open Finset PathPrune SquareLift.Shortfall

theorem literal_CH3_of_unmatched_moments {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    {e : Fin n → ℕ} (miss : shortfalls D e)
    (cap : 6854 * (∑ i, e i) + 100 * (∑ i, e i ^ 2) < 6960 * n + 3040 * (lowRows D).card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free _
  have pay := MatchCost.moment (isQFree_mono sub free) reg (by simpa using size) miss
  rw [Fintype.card_fin] at pay
  exact cap.not_ge pay

/-- One unmatched vertex on the smaller side in every row suffices,
including at n = 3r, with no further assumption on indegrees. -/
theorem literal_CH3_of_one_unmatched_per_row {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    (miss : shortfalls D (fun _ => 1)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_unmatched_moments hn hr loop deg size sub reg miss
  simp only [one_pow,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

end LeanCH.DirectCapstone
