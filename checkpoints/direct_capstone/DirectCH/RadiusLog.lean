import checkpoints.direct_capstone.DirectCH.Primitives

/-! # A logarithmic bound for the total loss up to half the cutoff -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

open Real

variable {Q x y d : ℝ}

/-- Use the reciprocal estimate up to 12Q/25, then the two-level estimate. -/
def charge (Q x : ℝ) : ℝ :=
  log Q - log (Q - 2 * min x (12 * Q / 25)) +
  240 / 157 * (log (Q - 157 / 80 * (12 * Q / 25)) -
    log (Q - 157 / 80 * max x (12 * Q / 25)))

theorem charge_zero (h : 0 < Q) : charge Q 0 = 0 := by
  simp [charge, min_eq_left (by positivity : (0 : ℝ) ≤ 12 * Q / 25),
    max_eq_right (by positivity : (0 : ℝ) ≤ 12 * Q / 25)]

private lemma log_step {u v : ℝ} (up : 0 < u) (vp : 0 < v) :
    (u - v) / u ≤ log u - log v := by
  have b := Real.log_le_sub_one_of_pos (div_pos vp up)
  rw [log_div vp.ne' up.ne'] at b
  rw [sub_div, div_self up.ne']
  linarith

private lemma low_step (h : 0 < Q) (xy : x ≤ y) (yb : y ≤ 12 * Q / 25)
    {r : ℝ} (b : r ≤ 2 / (Q - 2 * x)) :
    r * (y - x) ≤ log (Q - 2 * x) - log (Q - 2 * y) := by
  have t := log_step (by linarith : 0 < Q - 2 * x) (by linarith : 0 < Q - 2 * y)
  exact (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr xy)).trans (le_trans (le_of_eq (by ring)) t)

private lemma high_step (h : 0 < Q) (xy : x ≤ y) (yb : y ≤ Q / 2)
    {r : ℝ} (b : r ≤ 3 / (Q - 157 / 80 * x)) :
    r * (y - x) ≤ 240 / 157 * (log (Q - 157 / 80 * x) - log (Q - 157 / 80 * y)) := by
  have t := log_step (by linarith : 0 < Q - 157 / 80 * x)
    (by linarith : 0 < Q - 157 / 80 * y)
  refine (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr xy)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by norm_num : (0 : ℝ) ≤ 240 / 157))
  exact le_of_eq (by ring)

/-- A single step may cross the point where the estimate changes.
The two linear bounds suffice even for a step of arbitrary size. -/
theorem charge_step (h : 0 < Q) (xy : x ≤ y) (yb : y ≤ Q / 2)
    (b1 : d * (Q - 2 * x) ≤ 2 * (y - x))
    (b2 : d * (Q - 157 / 80 * x) ≤ 3 * (y - x)) :
    d ≤ charge Q y - charge Q x := by
  rcases xy.eq_or_lt with e | lt
  · subst y
    rw [sub_self]
    exact nonpos_of_mul_nonpos_left (by linarith only [b2] :
      d * (Q - 157 / 80 * x) ≤ 0) (by linarith)
  let r := d / (y - x)
  have div {a b : ℝ} (ap : 0 < a) (le : d * a ≤ b * (y-x)) : r ≤ b / a :=
    (div_le_div_iff₀ (sub_pos.mpr lt) ap).mpr le
  have hr : r * (y-x) = d := div_mul_cancel₀ d (sub_pos.mpr lt).ne'
  have l := div (by linarith : 0 < Q - 2 * x) b1
  have u := div (by linarith : 0 < Q - 157 / 80 * x) b2
  unfold charge
  rcases le_total y (12 * Q / 25) with lo | yl
  · rw [min_eq_left lo, min_eq_left (xy.trans lo), max_eq_right lo, max_eq_right (xy.trans lo)]
    linarith only [hr, low_step h xy lo l]
  rcases le_total (12 * Q / 25) x with hi | xl
  · rw [min_eq_right yl, min_eq_right hi, max_eq_left yl, max_eq_left hi]
    linarith only [hr, high_step h xy yb u]
  rw [min_eq_right yl, min_eq_left xl, max_eq_left yl, max_eq_right xl]
  have mid : r ≤ 3 / (Q - 157 / 80 * (12 * Q / 25)) :=
    u.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  linarith only [hr, low_step h xl le_rfl l, high_step h yl yb mid]

set_option maxRecDepth 3000 in
private lemma log25 : log 25 ≤ 323 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 25)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 323 / 100) 11)
  norm_num [sum_range_succ, Nat.factorial]

private lemma log232 : log (232 / 75) ≤ 57 / 50 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 232 / 75)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 57 / 50) 7)
  norm_num [sum_range_succ, Nat.factorial]

theorem charge_lt_five (h : 0 < Q) (xb : x ≤ Q / 2) : charge Q x < 5 := by
  have hm : 12 * Q / 25 ≤ Q / 2 := by linarith
  have m := charge_step (d := 0) h xb le_rfl
    (by linarith) (by linarith)
  unfold charge at m
  rw [min_eq_right hm, max_eq_left hm] at m
  have l : log Q - log (Q - 2 * (12 * Q / 25)) ≤ 323 / 100 := by
    rw [← log_div h.ne' (by linarith : Q - 2 * (12 * Q / 25) ≠ 0),
      show Q / (Q - 2 * (12 * Q / 25)) = 25 by rw [div_eq_iff (by linarith)]; ring]
    exact log25
  have u : log (Q - 157 / 80 * (12 * Q / 25)) -
      log (Q - 157 / 80 * (Q / 2)) ≤ 57 / 50 := by
    rw [← log_div (by linarith : Q - 157 / 80 * (12 * Q / 25) ≠ 0)
        (by linarith : Q - 157 / 80 * (Q / 2) ≠ 0),
      show (Q - 157 / 80 * (12 * Q / 25)) / (Q - 157 / 80 * (Q / 2)) =
        232 / 75 by rw [div_eq_iff (by linarith)]; ring]
    exact log232
  unfold charge
  linarith only [l, u, m]

end
end LeanCH.DirectCapstone.ShortCycle
