import checkpoints.direct_capstone.DirectCH.AdaptiveGain
import checkpoints.direct_capstone.DirectCH.AdaptiveMoment

/-! # A pointwise lower bound for the gain

Clip the increase at c. On a row with negative linear coefficient
skip the increase altogether. The saved cost covers the large values
of the gap weight in the estimate for the parent variation.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

def multiplier : ℝ := 21 / 40
def shift : ℝ := multiplier * tangent - stepSize * c ^ 2 / 2
def barrier (W : ℝ) := W - 1 - c - c ^ 2
def part (s : ℝ) := min c s / c
def pick (s I g : ℝ) := if I - c * g < 0 then 0 else min c s

lemma part_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ part s :=
  div_nonneg (le_min c_pos.le hs) c_pos.le

lemma part_le (s : ℝ) : part s ≤ 1 := (div_le_one c_pos).mpr (min_le_left _ _)
lemma times_part (s : ℝ) : c * part s = min c s := mul_div_cancel₀ _ c_pos.ne'

private lemma low_term {W e s g I : ℝ} (ws : 0 ≤ e) (ts : e / 2 ≤ s)
    (floor : c - beta * (s - e / 2) ≤ g)
    (cost : I ≤ W - 1 - s - e / 2 - g) :
    0 ≤ c * (barrier W - (I - c * g)) - shift * (g - c) -
      multiplier * min c s * g := by
  have sp : 0 ≤ s := by linarith only [ws, ts]
  have mg : min c s * g ≤ c * s + c * (g - c + beta * (s - e / 2)) := by
    have m := mul_le_mul_of_nonneg_right (min_le_left c s)
      (show 0 ≤ g - c + beta * (s - e / 2) by linarith only [floor])
    have l := mul_le_mul_of_nonneg_left (min_le_right c s) c_pos.le
    have v := mul_nonneg (le_min c_pos.le sp) (mul_nonneg beta_pos.le (sub_nonneg.mpr ts))
    linarith only [m, l, v]
  unfold barrier shift multiplier stepSize tangent
  unfold c beta at mg floor ⊢
  linarith only [mg, cost, ws, ts, floor]

private lemma high_term {W s g I b : ℝ} (big : 36716 / 10000 ≤ W)
    (hs : 0 ≤ s) (cost : I ≤ W - 1 - s - g)
    (bn : 0 ≤ b) (room : b ≤ 5 / 2 - c * g - c) :
    0 ≤ (barrier W + shift - multiplier * factor * part s * g) * b +
      c * part s * max (-(I - c * g)) 0 := by
  have up := part_le s
  have un := part_nn hs
  have token := mul_nonneg un (le_max_right (-(I - c * g)) 0)
  by_cases le : g ≤ 3 / 2
  · have ug : part s * g ≤ 3 / 2 := by
      linarith only [mul_le_mul_of_nonneg_left le un, up]
    have coef : 0 ≤ barrier W + shift - multiplier * factor * part s * g := by
      unfold barrier shift multiplier factor stepSize tangent c beta
      linarith only [ug, big]
    exact add_nonneg (mul_nonneg coef bn) (by rw [mul_assoc]; exact mul_nonneg c_pos.le token)
  have sq : (1 + c) * part s * g ≤
      W - 1 - c + part s * max (-(I - c * g)) 0 := by
    have cap : c * part s ≤ s := by rw [times_part]; exact min_le_right _ _
    have wind : 0 ≤ W - 1 - c - c * part s := by
      unfold c beta
      linarith only [big, up]
    have neg := le_max_left (-(I - c * g)) (0 : ℝ)
    linarith only [mul_le_mul_of_nonneg_left cost un, mul_le_mul_of_nonneg_left neg un,
      mul_le_mul_of_nonneg_left cap un, mul_nonneg wind (sub_nonneg.mpr up)]
  have base : 0 ≤ barrier W + shift - multiplier * factor * part s * g +
      multiplier * factor / (1 + c) * (part s * max (-(I - c * g)) 0) := by
    unfold barrier shift multiplier factor stepSize tangent
    unfold c beta at sq ⊢
    linarith only [sq, big]
  have allow : 0 ≤ c - multiplier * factor / (1 + c) * b := by
    unfold multiplier factor
    unfold c beta at room ⊢
    linarith only [room, le]
  linarith only [mul_nonneg base bn, mul_nonneg allow token]

/-- Charge one vertex, leaving a signed sum to be paid by the
second moment on its parents. Here s is the excess plus half the
vertex weight, and b is the nonnegative reverse allowance. -/
theorem row_gain {W e s g I b x : ℝ} (big : 36716 / 10000 ≤ W)
    (ws : 0 ≤ e) (ts : e / 2 ≤ s) (floor : c - beta * (s - e / 2) ≤ g)
    (cost : I ≤ W - 1 - s - e / 2 - g)
    (bn : 0 ≤ b) (room : b ≤ 5 / 2 - c * g - c) (eq : x = b + max c s - s)
    (gn : 0 ≤ g) :
    c * (I - c * g) - barrier W * x + shift * (g - x) +
      multiplier * (part s * (factor * g * b + g * (max c s - s)) - tangent * part s * g)
    ≤ gain (pick s I g) I g := by
  have hs : 0 ≤ s := by linarith only [ws, ts]
  have low := low_term ws ts floor cost
  have high := high_term big hs (by linarith only [cost, ws] : I ≤ W - 1 - s - g) bn room
  have adjust : min c s * (I - c * g - stepSize * c * g / 2) +
      c * part s * max (-(I - c * g)) 0 ≤ gain (pick s I g) I g := by
    rw [times_part]
    unfold gain pick
    split
    · rename_i neg
      rw [max_eq_left (neg_nonneg.mpr neg.le)]
      linarith only [mul_nonneg (le_min c_pos.le hs)
        (mul_nonneg (mul_nonneg step_pos.le c_pos.le) gn)]
    · rename_i pos
      rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt pos)), mul_zero, add_zero]
  have es : max c s - s = c - c * part s := by
    rw [times_part]
    linarith only [min_add_max c s]
  have ex : x = b + c - c * part s := by linarith only [eq, es]
  rw [ex, es]
  have pay := mul_nonneg (sub_nonneg.mpr (part_le s)) low
  rw [← times_part] at pay adjust
  unfold shift at high pay ⊢
  linarith only [high, pay, adjust]

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
