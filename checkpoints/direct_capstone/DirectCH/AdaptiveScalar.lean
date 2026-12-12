import checkpoints.direct_capstone.DirectCH.AdaptiveRow

/-! # The scalar contradiction for ordered cost at most five halves

Eliminate the arc mass first. The remaining upper bounds on the
gap mass and the weighted parent average have positive coefficients.
The final polynomial has positive coefficients in W − 3.6716.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

private def penalty (W : ℝ) := barrier W + shift

private def slope (W : ℝ) := beta - stepSize * (c + penalty W)

private def coeff (W : ℝ) :=
  1 + c ^ 2 - slope W +
    2 * stepSize * (c ^ 2 - shift + multiplier * tangent ^ 2 / 2 + beta * penalty W)

private lemma finish {W : ℝ} (big : 36716 / 10000 ≤ W) :
    slope W * W ^ 2 + 2 * stepSize * penalty W * (W + 13 / 5) +
      coeff W * (5 / 2) < 2 * W := by
  have nn := sub_nonneg.mpr big
  unfold coeff slope penalty barrier shift multiplier tangent stepSize c beta
  linarith only [nn, sq_nonneg (W - 36716 / 10000), pow_nonneg nn 3]

private lemma bound_average {G B : ℝ} (ng : 0 ≤ G) (small : G ≤ 5 / 2)
    (average : B ≤ c * G + factor * G * (beta * G - c)) : B ≤ 13 / 5 := by
  have u := mul_nonneg ng (sub_nonneg.mpr small)
  unfold factor c beta at average
  linarith only [average, u, small]

theorem incompatible {W G A B X : ℝ} (big : 36716 / 10000 ≤ W) (ng : 0 ≤ G)
    (small : G ≤ 5 / 2) (arcs : 2 * A + G ≤ W ^ 2)
    (average : B ≤ c * G + factor * G * (beta * G - c))
    (room : c * W ≤ B + beta * G)
    (cost : X ≤ B + beta * G + W - A)
    (lower : 2 * W + 2 * stepSize * (c * (A - c * G) - barrier W * X +
      shift * (G - X) - multiplier * (tangent ^ 2 / 2 * G)) ≤
        (1 + c ^ 2) * G + 2 * beta * A) : False := by
  have b := bound_average ng small average
  have wm : W ≤ 53 / 10 := by
    unfold c beta at room
    linarith only [b, small, room]
  have pos : 0 ≤ penalty W := by
    unfold penalty barrier shift multiplier tangent stepSize c beta
    linarith only [big]
  have sp : 0 ≤ slope W := by
    unfold slope penalty barrier shift multiplier tangent stepSize c beta
    linarith only [wm]
  have cp : 0 ≤ coeff W := by
    unfold coeff slope penalty barrier shift multiplier tangent stepSize c beta
    linarith only [big]
  have pp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) step_pos.le) pos
  have h : 2 * W ≤ slope W * W ^ 2 + 2 * stepSize * penalty W * (W + B) +
      coeff W * G := by
    have e := mul_le_mul_of_nonneg_left arcs sp
    have v := mul_le_mul_of_nonneg_left cost pp
    unfold slope penalty at e
    unfold penalty at v
    unfold coeff slope penalty
    linarith only [e, v, lower]
  have f := finish big
  linarith only [h, f, mul_le_mul_of_nonneg_left b pp, mul_le_mul_of_nonneg_left small cp]

end
end LeanCH.DirectCapstone.PathPrune.Adaptive
