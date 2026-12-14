import checkpoints.direct_capstone.DirectCH.DiagonalCore
import checkpoints.direct_capstone.DirectCH.DuplexDegree

/-! # Pricing only opposite corners of directed squares -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

def middle (w z : V → ℝ) (t : ℝ) (i : V) := t * w i - z i

/-- The two ends of each square diagonal share its cost. -/
structure Prices (D : V → V → Prop) (w z : V → ℝ) (t : ℝ) : Prop where
  nn : ∀ i, 0 ≤ z i
  cap : ∀ i, z i ≤ t * w i
  link : ∀ i j, hasWalk D 2 i j → hasWalk D 2 j i →
    middle w z t i * middle w z t j ≤ z i * w j + w i * z j

def diagonals (D : V → V → Prop) [DecidableRel D] :=
  (gaps D).filter fun e => hasWalk D 2 e.1 e.2 ∧ hasWalk D 2 e.2 e.1

theorem corners (free : IsQFree D 3) : Corners D (arrows D) (gaps D) (diagonals D) := by
  intro i j k l ij kl jk li
  have e := arc_corners free i j k l ij kl jk li
  exact ⟨e.1,mem_filter.mpr ⟨e.2,⟨k,jk,l,mem_arrows.mp kl,rfl⟩,⟨i,li,j,mem_arrows.mp ij,rfl⟩⟩⟩

lemma Prices.space (p : Prices D w z t) (nn : ∀ i, 0 ≤ w i) :
    pairMass (middle w z t) (diagonals D) ≤ 2 * crossMass z w (gaps D) := by
  have eq : crossMass w z (gaps D) = crossMass z w (gaps D) := by
    rw [← Cost.sum_chargeAt, ← Cost.sum_chargeAt, Cost.flip_chargeAt]
  rw [show 2 * crossMass z w (gaps D) = crossMass z w (gaps D) + crossMass w z (gaps D) by rw [eq,two_mul]]
  unfold pairMass crossMass
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum fun e he =>
    p.link e.1 e.2 (mem_filter.mp he).2.1 (mem_filter.mp he).2.2) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ =>
    add_nonneg (mul_nonneg (p.nn _) (nn _)) (mul_nonneg (nn _) (p.nn _))

theorem Prices.joint (p : Prices D w z t) (free : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (deg : ∀ i, r ≤ ∑ j ∈ outN D i, w j) :
    crossMass w z (arrows D) + crossMass z w (gaps D) ≤ ((∑ j, w j) - r) * ∑ i, z i := by
  have col : crossMass w z (arrows D) = ∑ i, z i * ∑ j ∈ inN D i, w j := by
    rw [crossMass, ← univ_inter (arrows _), ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type,
      sum_comm]
    simp only [inN, sum_filter, mul_sum, mul_ite, mul_zero, mem_arrows]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  rw [col, ← Cost.sum_chargeAt, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := SeymourCuts.mass free w i
  have eq : rowSet (gaps D) i = SeymourCuts.holes D i := by
    ext; simp [row_mem,SeymourCuts.holes,ne_comm]
  unfold Cost.chargeAt
  rw [eq, ← mul_add, mul_comm _ (z i)]
  apply mul_le_mul_of_nonneg_left _ (p.nn i)
  linarith only [h,deg i, show 0 ≤ w i from by exact nn i]

theorem weighted_cost (p : Prices D w z t) (free : IsQFree D 3)
    (nn : ∀ i, 0 ≤ w i) (tp : 0 ≤ t)
    (deg : ∀ i, r ≤ ∑ j ∈ outN D i, w j)
    (localPrice : ∀ i, ∀ U ⊆ outN D i, (∑ j ∈ U, middle w z t j) ≤
       (∑ k ∈ reached D i U, w k) + ((∑ j ∈ outN D i, w j) - r)) :
    (2 + 2*t) * (∑ i, w i) * r + (∑ i, w i ^ 2) ≤
      (∑ i, w i)^2 + 2 * ((∑ i, w i) - r) * ∑ i, z i := by
  have b := (corners free).two_prices (b := fun i => (∑ j ∈ outN D i, w j) - r)
    (Cost.gap_symm D) nn (fun i => sub_nonneg.mpr (p.cap i)) (by
      intro i U sub
      rw [Duplex.arcs_row] at sub
      rw [Duplex.reach_eq]
      exact localPrice i U sub)
  have fee : PathPrune.budget w (fun i => (∑ j ∈ outN D i, w j) - r) =
      pairMass w (arrows D) - (∑ i, w i) * r := by
    rw [PathPrune.budget, arc_rows]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  have rev : crossMass w (fun i => t * w i - z i) (arrows D) =
      t * pairMass w (arrows D) - crossMass w z (arrows D) := by
    unfold crossMass pairMass
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have total : (∑ i, w i) * r ≤ pairMass w (arrows D) := by
    rw [arc_rows,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (deg i) (nn i)
  change 2 * crossMass w (middle w z t) _ ≤ _ at b
  change crossMass w (middle w z t) _ = _ at rev
  rw [rev,fee] at b
  linarith! only [b,p.space nn,p.joint free nn deg,Cost.pair_square free w,
    mul_le_mul_of_nonneg_left total tp]

end
end LeanCH.DirectCapstone.DiagonalRepair
