import checkpoints.direct_capstone.DirectCH.DuplexSupply

/-! # Raising all intermediate prices on a set of targets -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
open Adaptive
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}



open Separation.Price

/-- The rate on every source outside the chosen part already pays
the full increase. Charge only sources in both the set and the selection. -/
private lemma raised (F : Data D w d) (H : Front D w h)
    (pick : ∀ i, T i = (outN D i).filter fun j => h i j < cutoff)
    (Z : Finset V) (i : V) (S : Finset V) (sub : S ⊆ outN D i) :
    (∑ j ∈ S, (c * w j + 15 / 1000 * part w Z j)) ≤
      (∑ j ∈ reached D i S, w j) + 15 / 1000 * mass w (T i ∩ Z) := by
  have dom := (H i).dominated F.pos (cost_submodular D _ F.nn i)
    (show S ⊆ rowSet (arrows D) i by rwa [arcs_row])
  rw [cost, reach_eq] at dom
  have cap : (∑ j ∈ S, part w (T i ∩ Z) j) ≤ mass w (T i ∩ Z) := by
    rw [part_sum]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun k _ _ => F.nn k)
  refine le_trans ?_ (add_le_add dom (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 15 / 1000)))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have lo := mul_le_mul_of_nonneg_left (F.floor H i j (sub hj)) (F.nn j)
  by_cases z : j ∈ Z
  · by_cases a : j ∈ T i
    · simp only [part,mem_inter,a,z,and_self,ite_true]
      linarith only [lo]
    have ge : cutoff ≤ h i j := le_of_not_gt fun lt =>
      a (by rw [pick]; exact mem_filter.mpr ⟨sub hj,lt⟩)
    have le := mul_le_mul_of_nonneg_left ge (F.nn j)
    unfold cutoff at le
    simp only [part,mem_inter,a,z,false_and,ite_true,ite_false]
    linarith only [le]
  simp only [part,mem_inter,z,and_false,ite_false]
  linarith only [lo]

private lemma patch (F : Data D w d) (Z : Finset V)
    (sm : mass w Z ≤ 253 / 1000) :
    pairMass (part w Z) (gaps D) ≤ (253 / 1000 : ℝ)^2 := by
  have nn (j) : 0 ≤ part w Z j := by unfold part; split <;> simp [F.nn]
  have tot : (∑ i, part w Z i) ≤ 253 / 1000 := by rw [part_sum,univ_inter]; exact sm
  rw [gap_rows]
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)) (nn i)) ?_
  rw [← sum_mul, sq]
  exact mul_le_mul tot tot (sum_nonneg fun i _ => nn i) (by norm_num)

/-- Indegree less the selected incoming mass has a bound on every
small region. The error is absolute, even on overlapping regions. -/
theorem pressure (F : Data D w d) (H : Front D w h)
    (pick : ∀ i, T i = (outN D i).filter fun j => h i j < cutoff)
    (Z : Finset V) (sm : mass w Z ≤ 253 / 1000) :
    (∑ j ∈ Z, w j * (mass w (inN D j) - c * mass w (SeymourCuts.holes D j) - load w T j))
      ≤ 9 / 10000 := by
  have nn (i) : 0 ≤ c * w i + 15 / 1000 * part w Z i := by
    apply add_nonneg (mul_nonneg c_pos.le (F.nn i))
    exact mul_nonneg (by norm_num) (by unfold part; split <;> simp [F.nn])
  have m := mixed_gaps F.free F.nn nn (b := fun i => 15 / 1000 * mass w (T i ∩ Z))
    (raised F H pick Z)
  have total : budget w (fun i => 15 / 1000 * mass w (T i ∩ Z)) =
      15 / 1000 * (∑ i, w i * mass w (T i ∩ Z)) := by
    rw [budget,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have arc : pairMass w (arrows D) = d := by
    rw [arc_rows]
    change (∑ i, w i * mass w (outN D i)) = d
    simp_rw [F.reg, ← sum_mul, F.total, one_mul]
  have gap := Cost.pair_square F.free w
  rw [F.total,arc] at gap
  rw [arc_right, gap_square, total, arc, part_gaps, part_right] at m
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (w _) c, ← mul_sum, load_on]
  have lo := F.lo
  unfold goal at lo
  unfold c beta mass at m ⊢
  linarith only [gap,lo,m,patch F Z sm,
    show 0 ≤ ∑ i, w i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

end
end LeanCH.DirectCapstone.PathPrune.Duplex
