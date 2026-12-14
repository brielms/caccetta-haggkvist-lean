import checkpoints.direct_capstone.DirectCH.DiagonalCover

/-! # Literal cycle bounds from the cost of covering square diagonals -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

/-- With no opposite two-step walks the discounts vanish. -/
theorem no_squares (free : IsQFree D 4) (nn : ∀ i, 0 ≤ w i)
    (deg : ∀ i, r ≤ ∑ j ∈ outN D i, w j) :
    (2 + Real.sqrt 2) * (∑ i, w i) * r + (∑ i, w i ^ 2) ≤ (∑ i, w i) ^ 2 := by
  have p : Prices D w (fun _ => 0) (Real.sqrt 2 / 2) := by
    refine ⟨fun _ => le_rfl, fun i => mul_nonneg (by positivity) (nn i), fun i j a b => ?_⟩
    exact False.elim (free 4 (by decide) le_rfl i (hasWalk_trans a b))
  have a := priced_degree p (fun l hl le => free l hl (by omega)) nn (by positivity)
    (by linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) deg
  simpa only [sum_const_zero,mul_zero,add_zero,
    show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring] using a

end
end LeanCH.DirectCapstone.DiagonalRepair

namespace LeanCH.DirectCapstone
open Finset DiagonalRepair

theorem literal_CH3_of_square_diagonal_cover {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {B : Finset (Fin n)} (hit : Cover (chAdj G n) 3 B) (small : 8 * B.card ^ 2 ≤ n ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ free deg
  have big := cover_bound (w := fun _ => 1) free (fun _ => zero_le_one)
    (by simp [hn]) (fun i => by
      simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin]
      exact_mod_cast size.trans (Nat.mul_le_mul_left 3 (deg i))) hit
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at big
  exact small.not_gt (by exact_mod_cast big)

theorem literal_CH3_of_fractional_diagonals {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {f : Fin n → ℝ} (hit : Fractional (chAdj G n) f)
    (small : 614 * (∑ i, f i) ≤ 207 * n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ free deg
  have big := fractional_bound (w := fun _ => 1) free (fun _ => zero_le_one)
    (by simp [hn]) (fun i => by
      simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin]
      exact_mod_cast size.trans (Nat.mul_le_mul_left 3 (deg i))) hit
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at big
  exact small.not_gt big

end LeanCH.DirectCapstone
