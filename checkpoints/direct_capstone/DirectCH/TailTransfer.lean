import checkpoints.direct_capstone.DirectCH.TailMinimum
import checkpoints.direct_capstone.DirectCH.AdaptiveLocal

/-! # Transferring a minimum and average bound to an entire lower tail -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Tail

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {α b t : ℝ}

/-- On every support, combine a common lower bound f with the mean
outgoing mass, including a half-diagonal in the latter. -/
def Mixed (D : V → V → Prop) [DecidableRel D] (α b : ℝ) : Prop :=
  ∀ (p : V → ℝ) (f : ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < p i → f ≤ outLoad D p i) →
    α * (∑ i, p i * (outLoad D p i - f + p i / 2)) ≤
      (∑ i, p i) * (b * (∑ i, p i) - f)

/-- At the minimum the total clipped price is exactly the fraction
used in the mixed bound. This cancels its coefficient. -/
theorem at_minimum (irr : ∀ i, ¬ D i i) (ap : 0 < α) (bound : Mixed D α b)
    (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) (best : Best D α w t) :
    -2 * α * b ≤ score D α w t := by
  let p := qhCut D w t
  let f := α * t - area D w t
  have pn (i) : 0 ≤ p i := qhCut_nonneg D nn t i
  have pm : ∑ i, p i = α := mass nn (fun s => best w s nn tot)
  have fl (i) (hi : 0 < p i) : f + qhSlackB D w t i ≤ outLoad D p i :=
    floor irr nn tot best i (hi.trans_le (qhCut_le D w t i))
  have high (i) (hi : 0 < p i) : f ≤ outLoad D p i :=
    (le_add_of_nonneg_right (show 0 ≤ qhSlackB D w t i from le_max_left _ _)).trans (fl i hi)
  have h := bound p f pn high
  rw [pm] at h
  have lo : area D w t ≤ 2 * ∑ i, p i * (outLoad D p i - f + p i / 2) := by
    rw [area,mul_sum]
    apply sum_le_sum
    intro i _
    rw [quadHingeTerm_eq_cut_sq_add_slack D nn]
    change p i ^ 2 + 2 * p i * qhSlackB D w t i ≤ _
    rcases (pn i).eq_or_lt with e | hi
    · simp [← e]
    linarith only [mul_le_mul_of_nonneg_left (fl i hi) (pn i)]
  have hi := (mul_le_mul_iff_right₀ ap).mp h
  unfold f at lo hi
  unfold score
  linarith only [lo,hi]

/-- Test arbitrary prices and an arbitrary real threshold. -/
theorem transfer (irr : ∀ i, ¬ D i i) (ap : 0 < α) (al : α ≤ 1) (bound : Mixed D α b)
    (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) (t : ℝ) :
    2 * α * (t - b) ≤ area D w t := by
  obtain ⟨p,s,pn,pt,best⟩ := minimum irr ap.le al nn tot
  have lo := (at_minimum irr ap bound pn pt best).trans (best w t nn tot)
  unfold score at lo
  linarith only [lo]

/-- Choose the bottom fraction continuously by filling the interval
starting at each vertex's incoming mass. -/
lemma choose_cut (irr : ∀ i, ¬ D i i) (ap : 0 ≤ α) (al : α ≤ 1)
    (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) :
    ∃ t : ℝ, ∑ i, qhCut D w t i = α := by
  have cont : Continuous (fun u : ℝ => ∑ i, qhCut D w u i) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
  have lo : (∑ i, qhCut D w 0 i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have p : 0 ≤ inLoad D w i := sum_nonneg fun j _ => nn j
    rw [qhCut,max_eq_left (sub_nonpos.mpr p),min_eq_right (nn i)]
  have hi : (∑ i, qhCut D w 1 i) = 1 := by
    refine Eq.trans (sum_congr rfl ?_) tot
    intro i _
    have le := sum_le_sum_of_subset_of_nonneg (f := w)
      (subset_univ (insert i (inN D i))) (fun j _ _ => nn j)
    rw [sum_insert (by simp [mem_inN,irr i]),tot] at le
    exact min_eq_left (le_trans (le_sub_iff_add_le.mpr le) (le_max_right _ _))
  obtain ⟨t,_,hit⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show α ∈ Set.Icc (∑ i, qhCut D w 0 i) (∑ i, qhCut D w 1 i) by rw [lo,hi]; exact ⟨ap,al⟩)
  exact ⟨t,hit⟩

theorem fraction (irr : ∀ i, ¬ D i i) (ap : 0 < α) (al : α ≤ 1) (bound : Mixed D α b)
    (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) :
    ∃ z : V → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ w i) ∧ (∑ i, z i) = α ∧
      (∑ i, z i * (inLoad D w i + z i / 2)) ≤ α * b := by
  obtain ⟨t,hit⟩ := choose_cut irr ap.le al nn tot
  let z := qhCut D w t
  refine ⟨z,qhCut_nonneg D nn t,qhCut_le D w t,hit,?_⟩
  have eq : area D w t = 2 * α * t - 2 * ∑ i, z i * (inLoad D w i + z i / 2) := by
    rw [← hit,area,mul_assoc,sum_mul,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← quadHingeTerm_eq_min_max (nn i)]
    unfold z qhCut
    ring
  linarith only [eq,transfer irr ap al bound nn tot t]

end Tail

end
end LeanCH.DirectCapstone.SquareLift
