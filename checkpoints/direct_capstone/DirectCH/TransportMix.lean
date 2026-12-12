import checkpoints.direct_capstone.DirectCH.TransportEleven

/-! # Both endpoints and every intermediate mix fail the transport target -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate.Eleven
open Finset PathPrune
noncomputable section

def left (t : ℝ) (i : Fin 11) : ℝ := (1-t) * p i + t * w i
def right (t : ℝ) (i : Fin 11) : ℝ := (1-t) * w i + t * p i

def r (i : Fin 11) : ℤ := (p i : ℤ) - w i

/-- The squared distance and the signed quadratic value, with integer prices. -/
theorem difference :
    (∑ i, r i) = 0 ∧ (∑ i, (r i) ^ 2) = 123775258932 ∧
    (∑ i, (r i) ^ 2) + 3 * (∑ i, r i * ∑ j ∈ outN edge i, r j) = 65293997220 := by
  decide +kernel

theorem real_difference :
    let x := fun i => (p i : ℝ) - w i
    (∑ i, (x i) ^ 2) = 123775258932 ∧ value edge 3 x = 65293997220 := by
  let x := fun i => (p i : ℝ) - w i
  have hz : (∑ i, x i) = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) difference.1
    simpa [r, x] using h
  have d : (∑ i, x i ^ 2) = 123775258932 := by
    have h := congrArg (Int.cast : ℤ → ℝ) difference.2.1
    simpa [r, x] using h
  have v : (∑ i, x i ^ 2) + 3 * (∑ i, x i * ∑ j ∈ outN edge i, x j) = 65293997220 := by
    have h := congrArg (Int.cast : ℤ → ℝ) difference.2.2
    simpa [r, x] using h
  refine ⟨d, ?_⟩
  change value edge 3 x = _
  rw [value, arc_rows, distinctMass]
  simp only [hz, zero_sub, mul_neg, sum_neg_distrib, sub_neg_eq_add, Nat.cast_ofNat]
  simp only [sq] at v
  linarith only [v]

private lemma cut_eval (t : ℝ) :
    3 * (crossMass (left t) (right t) sources - 2 * crossMass (left t) (right t) targets) -
      ((1-2*t)^2 * 123775258932 - 2 * (2*t-t^2) * 65293997220) =
      101886868926 - 109501304895 * t - 675965466756 * t ^ 2 := by
  norm_num [crossMass, sources, targets, left, right, p, w, Finset.sum_insert]
  ring

/-- At t=0 this beats the separate-price allowance. At t=1/2 the
common prices are half the sum and their allowance is one quarter of
the sum-price allowance. Both bounds fail throughout the interpolation. -/
theorem all_mixes {t d : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (pay : Earns edge 3 1 (left t) (right t) d) :
    let x := fun i => (p i : ℝ) - w i
    (1 - 2 * t) ^ 2 * (∑ i, x i ^ 2) - 2 * (2 * t - t ^ 2) * value edge 3 x <
      3 * (2 * crossMass (left t) (right t) (arrows edge) - d) := by
  dsimp only
  rw [real_difference.1, real_difference.2]
  rcases le_total t (1/5) with low | high
  · have c := two_arc_cut pay
    have b := mul_le_mul_of_nonneg_right low lo
    linarith only [low, b, c, cut_eval t]
  have a : d ≤ 2 * crossMass (left t) (right t) (arrows edge) := Pays.cap pay
  have z := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 5*t - 1 by linarith only [high])
  have z' : 0 < 2*t - t^2 := by nlinarith only [high, mul_le_mul_of_nonneg_left hi lo]
  linarith only [a, z, z']

end
end LeanCH.DirectCapstone.SquareRate.Eleven
