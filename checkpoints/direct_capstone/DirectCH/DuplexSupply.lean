import checkpoints.direct_capstone.DirectCH.DuplexCut

/-! # A large family of nearly extremal subsets in the outgoing rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


open Adaptive

theorem supply (F : Data D w d) :
    ∃ T, Selection D w T ∧
      (∃ h, Front D w h ∧ ∀ i, T i = (outN D i).filter fun j => h i j < cutoff) ∧
      213 / 1000 < size w T := by
  obtain ⟨h,H⟩ := prices D (arrows D) (gaps D) F.pos F.nn
  obtain ⟨g,G⟩ := prices (revAdj D) (flipSet (arrows D)) (gaps D) F.pos F.nn
  let T (i) := (outN D i).filter fun j => h i j < cutoff
  have s : Selection D w T := by
    refine ⟨fun i => filter_subset _ _, fun i => ?_⟩
    have e := (H.threshold F.pos i cutoff).1
    rw [arcs_row, cost, reach_eq] at e
    unfold mass T
    rw [← e, mul_sum]
    exact sum_le_sum fun j hj => (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2.le
      (F.nn j)).trans_eq (mul_comm _ _)
  refine ⟨T,s,⟨h,H,fun _ => rfl⟩,?_⟩
  have a := (add_le_add_left (low_product F H s (fun _ => rfl))
    (2 * c * pairMass w (arrows D))).trans (product F.free F.pos H G c_pos (F.floor H))
  have m : pairMass w (arrows D) = d := by
    rw [arc_rows]
    change (∑ i, w i * mass w (outN D i)) = d
    simp_rw [F.reg, ← sum_mul, F.total, one_mul]
  have gap := Cost.pair_square F.free w
  rw [F.total, m] at gap
  rw [m] at a
  have b := F.lo
  unfold goal at b
  unfold cutoff c beta at a
  linarith only [a, b, gap, show 0 ≤ ∑ i, w i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

end
end LeanCH.DirectCapstone.PathPrune.Duplex
