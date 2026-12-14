import checkpoints.direct_capstone.DirectCH.DiagonalLiteral

/-! # The signed product inequality with only square diagonals in the second budget -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

open Duplex SquareRate
variable {v : V → ℝ} {h : V → V → ℝ}

private lemma pay_row (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h) (low : Floor D h (1 / 2))
    {g : V → V → ℝ} (G : SquareRate.Prices (revAdj D) (flipSet (arrows D)) (diagonals D) w v g)
    (i : V) :
    2 * (∑ j ∈ outN D i, v j) - (∑ j ∈ outN D i, v j * g j i) ≤
      ∑ k ∈ rowSet (gaps D) i, w k * (quote D h i k * (2 - quote D h k i)) := by
  let f j := 1 / h i j * max 0 (2 - g j i)
  have pos (j) (hj : j ∈ outN D i) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (low i j hj)
  have nn (a b) := nonneg (by norm_num : (0:ℝ) < 1 / 2) low a b
  have sn (k) : 0 ≤ 2 - quote D h k i := by
    have l := (nn k i).2
    unfold Duplex.residual at l
    linarith only [l]
  apply le_trans (b := ∑ j ∈ outN D i, v j * h i j * f j)
  · rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have a := pos j hj
    unfold f
    rw [← mul_assoc (v j * h i j), show v j * h i j * (1 / h i j) = v j by field_simp]
    linarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (2 - g j i)) (pv j).le]
  refine transfer (fun j _ => mul_nonneg (pv j).le ((H i).nn j)) (fun k _ => (pw k).le)
    (fun j hj => mul_nonneg (one_div_nonneg.mpr (pos j hj).le) (le_max_left _ _))
    (fun k _ => mul_nonneg (nn i k).1 (sn k)) ?_
  intro S hs
  rw [← arcs_row] at hs
  apply ((H i).dominated pv (SquareRate.cost_submodular D _ (fun k => (pw k).le) i) hs).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => (pw k).le)
  intro k hk
  obtain ⟨a,j,hj,jk⟩ := mem_targets.mp hk
  have ij := row_mem.mp (hs hj)
  refine mem_filter.mpr ⟨row_mem.mpr a,j,hj,?_⟩
  apply mul_le_mul (low_quote (mem_outN.mpr (mem_arrows.mp ij)) jk) _ (le_max_left _ _) (nn i k).1
  refine max_le (sn k) (sub_le_sub_left ?_ _)
  rcases quote_cases D h k i with zero|⟨l,kl,li,eq⟩
  · rw [zero]; exact (G j).nn i
  have rel := SquareRate.reciprocal pw pv H G (i := k) (l := j) (by
    intro x y kx jy xy
    have yj := flip_mem.mp jy
    have b := arc_corners free k x y j kx yj xy jk
    exact ⟨Cost.gap_symm _ _ _ b.1, mem_filter.mpr ⟨Cost.gap_symm _ _ _ b.2,
      ⟨k,jk,x,mem_arrows.mp kx,rfl⟩,⟨y,xy,j,mem_arrows.mp yj,rfl⟩⟩⟩)
    (mem_arrows.mpr (mem_outN.mp kl)) (flip_mem.mpr ij) li
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (low k l kl)
  rw [eq,div_le_iff₀ hp,mul_comm]
  exact rel

/-- This bound allows either sign of each factor. -/
theorem signed_product (free : IsQFree D 3) (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h) (low : Floor D h (1 / 2)) :
    ledger D w (fun i k => (1 - quote D h i k) * (1 - quote D h k i)) +
      2 * crossMass w v (arrows D) ≤ pairMass w (gaps D) + pairMass v (diagonals D) := by
  obtain ⟨g,G⟩ := SquareRate.prices (revAdj D) (flipSet (arrows D)) (diagonals D) pw (fun j => (pv j).le)
  have flip : (∑ i, w i * ∑ j ∈ outN D i, v j * g j i) =
      ∑ j, v j * ∑ i ∈ rowSet (flipSet (arrows D)) j, w i * g j i := by
    simp only [outN,rowSet,sum_filter,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases e : D i j <;> simp [flip_mem,e,mul_left_comm]
  have b : (∑ i, w i * ∑ j ∈ outN D i, v j * g j i) ≤ pairMass v (diagonals D) := by
    change _ ≤ crossMass v v _
    rw [flip, ← Cost.sum_rows_cross]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (G.cap (fun j => (pv j).le) i) (pv i).le
  have a := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (pay_row free pw pv H low G i) (pw i).le
  have c := ledger_swap D w (quote D h)
  have e (i k) : (1 - quote D h i k) * (1 - quote D h k i) =
      1 - quote D h i k * (2 - quote D h k i) + quote D h i k - quote D h k i := by ring
  rw [← Cost.sum_rows_cross, ← Cost.self_chargeAt]
  simp only [ledger, e, Cost.chargeAt, arcs_row, mul_sub, mul_add, mul_one, sum_sub_distrib,
    sum_add_distrib, mul_left_comm (w _) (2 : ℝ), ← mul_sum] at a c ⊢
  linarith only [a,b,c]

end
end LeanCH.DirectCapstone.DiagonalRepair
