import checkpoints.direct_capstone.DirectCH.HingeCover

/-! # The hinge at an arbitrary threshold and exchange of the two weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


omit [DecidableEq V] in
private lemma evaluate (nw : ∀ i, 0 ≤ w i) (cut : qhCut D w t = x) (i : V) :
    quadHingeTerm t (inLoad D w i) (w i) =
      2 * t * x i - 2 * (x i * inLoad D w i) - x i ^ 2 := by
  rw [← cut]
  have h := nw i
  unfold quadHingeTerm qhCut
  split_ifs with l r
  · rw [max_eq_left (by linarith only [l] : t - inLoad D w i ≤ 0),min_eq_right h]
    ring
  · rw [max_eq_right (by linarith only [l] : 0 ≤ t - inLoad D w i),
      min_eq_right (by linarith only [r] : t - inLoad D w i ≤ w i)]
    ring
  rw [max_eq_right (by linarith only [l] : 0 ≤ t - inLoad D w i),
    min_eq_left (by linarith only [r] : w i ≤ t - inLoad D w i)]
  ring

/-- Changing the threshold with the split held fixed contributes exactly
a negative square. The split need only be realized at the stated threshold. -/
theorem split_value (hf : IsQFree D 2) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (cut : qhCut D (x + y) t = x) :
    quadHingeObj 3 D (x + y) t =
      -(∑ i, (x i * lower D x y i + y i * upper D x y i)) - 3 * (t - ∑ i, x i)^2 := by
  let w := x + y
  have nw (i : V) : 0 ≤ w i := add_nonneg (nx i) (ny i)
  have row (i : V) :
      x i * lower D x y i + y i * upper D x y i =
        3 * (w i * outLoad D x i) - w i * nonEdgeLoad D w i +
        3 * (x i * inLoad D w i) + 3 * x i ^ 2 - 3 * x i * (∑ j, x j) := by
    have add : nonEdgeLoad D w i = nonEdgeLoad D x i + nonEdgeLoad D y i := by
      have h := split_gap D w t i
      have comp : qhComp D w t = y := by
        funext j
        rw [qhComp, show qhCut D w t = x from cut]
        exact add_sub_cancel_left (x j) (y j)
      rw [show qhCut D w t = x from cut,comp] at h
      exact h
    rw [add,show w i = x i + y i from rfl]
    have e := difference hf x y i
    change lower D x y i - upper D x y i = 3 * (inLoad D w i + x i - ∑ j, x j) at e
    rw [show lower D x y i = 3 * (inLoad D w i + x i - ∑ j, x j) + upper D x y i from
      sub_eq_iff_eq_add.mp e]
    unfold upper
    ring
  change quadHingeObj 3 D w t = _
  rw [quadHingeObj,show fdnConst 3 = 3 by norm_num [fdnConst],nonEdgeQuad_eq_sum_nonEdgeLoad]
  simp only [evaluate nw cut,row,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_mul_inLoad_eq_outLoad D w x]
  ring

end
end LeanCH.DirectCapstone.HingePair
