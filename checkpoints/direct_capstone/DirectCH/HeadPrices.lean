import checkpoints.direct_capstone.DirectCH.LocalDiscount

/-! # A discount determined by the incoming prices at each vertex -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Concessions
open PathPrune PathPrune.Duplex DiagonalRepair SquareRate UnitLoads

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {u w : V → ℝ} {h : V → V → ℝ}

/-- One number per head, read off before any discounting takes place. -/
def keep (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (j : V) :=
  (insert 1 ((inN D j).image (fun i => h i j))).min' (insert_nonempty _ _)

def cutback (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) (j : V) :=
  w j - w j * keep D h j

omit [DecidableEq V] in
theorem keep_le {i j} (ij : D i j) (h : V → V → ℝ) : keep D h j ≤ h i j :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem (fun i => h i j) (mem_inN.mpr ij)))

omit [DecidableEq V] in
theorem keep_bounds {b : ℝ} (one : b < 1) (low : ∀ i j, D i j → b < h i j) (j : V) :
    b < keep D h j ∧ keep D h j ≤ 1 := by
  refine ⟨?_, min'_le _ _ (mem_insert_self _ _)⟩
  unfold keep
  generalize_proofs ne
  obtain e|e := mem_insert.mp (min'_mem _ ne)
  · exact one.trans_eq e.symm
  obtain ⟨i,ij,e⟩ := mem_image.mp e
  exact (low i j (mem_inN.mp ij)).trans_eq e

/-- Each row can afford the head's smallest incoming rate. The result
holds simultaneously on every subset of every row. -/
theorem cutback_fits (H : Law D u w h) : Fits D u w (cutback D w h) := by
  have pos (j) := (keep_bounds (D := D) (h := h) zero_lt_one
    (fun i k e => H.pos i k (mem_outN.mpr e)) j).1
  unfold Fits cutback
  simp only [sub_sub_cancel]
  refine ⟨fun j => mul_pos (H.pv j) (pos j),?_⟩
  intro i T sub
  have row := H.front i
  rw [arcs_row] at row
  have cap := row.dominated H.pv (cost_submodular D _ (fun k => (H.pw k).le) i) sub
  rw [SquareRate.cost,reach_eq] at cap
  exact (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
    (keep_le (mem_outN.mp (sub hj)) h) (H.pv j).le)).trans cap

theorem cutback_plan (H : Law D u w h) :
    Plan D u w (cutback D w h) (reserve D u w (cutback D w h)) :=
  (cutback_fits H).plan H.pw

variable [Nonempty V]

/-- Equalized shifted rows let the root weight survive the induction
on a smaller support, even before completing the graph. -/
theorem retained_floor (F : ShiftFirst D 3)
    (H : Law D (forward D) (forward D) h) (i j : V) (ij : D i j) : 2 / 3 < h i j := by
  let w := forward D
  have pw : ∀ a, 0 < w a := H.pv
  obtain ⟨S,sub,js,b⟩ := (H.front i).witness j (by rw [arcs_row]; exact mem_outN.mpr ij)
  rw [arcs_row] at sub
  have hi : i ∉ S := fun y => isQFree_irrefl (by decide) F.free i (mem_outN.mp (sub y))
  let z (k : V) := if k ∈ S then w k else 0
  have nn (k : V) : 0 ≤ z k := by unfold z; split; exact (pw k).le; exact le_rfl
  obtain ⟨k,pk,small⟩ := F.boundary z nn ⟨j,by simpa [z,js] using pw j⟩ ⟨i,by simp [z,hi]⟩
  have ks : k ∈ S := by by_contra off; simp [z,off] at pk
  have child : w k + 3 * (∑ l ∈ outN D k ∩ S, w l) ≤ ∑ l ∈ S, w l := by
    simp only [z,ks,↓reduceIte,Nat.cast_ofNat,← sum_filter,filter_mem_eq_inter,univ_inter] at small
    exact small
  have leave := leave_mass F.free (fun k => (pw k).le) sub ks
  have hiS := b S Subset.rfl
  rw [show S \ S = ∅ by simp,show SquareRate.cost D (gaps D) (forward D) i ∅ = 0 by
    simp [SquareRate.cost,targets],sub_zero,SquareRate.cost,reach_eq] at hiS
  apply (mul_lt_mul_iff_left₀ (sum_pos (s := S) (fun l _ => pw l) ⟨j,js⟩)).mp
  unfold w at *
  linarith only [child,leave,hiS,(forward_exact F k).2,(forward_exact F i).2,pw i]

/-- No intermediate vertex loses a third of its mass. -/
theorem cutback_bounds (F : ShiftFirst D 3)
    (H : Law D (forward D) (forward D) h) (j) :
    0 ≤ cutback D (forward D) h j ∧ cutback D (forward D) h j < forward D j / 3 := by
  have b := keep_bounds (by norm_num : (2:ℝ)/3 < 1) (retained_floor F H) j
  unfold cutback
  constructor
  · exact sub_nonneg.mpr (mul_le_of_le_one_right (H.pv j).le b.2)
  linarith only [mul_lt_mul_of_pos_left b.1 (H.pv j)]

end Concessions

end
end LeanCH.DirectCapstone.SquareLift
