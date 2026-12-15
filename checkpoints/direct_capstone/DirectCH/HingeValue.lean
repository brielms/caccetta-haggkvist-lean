import checkpoints.direct_capstone.DirectCH.HingePair

/-! # Conservation of the hinge value and the converse implication -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


omit [DecidableEq V] in
private lemma site (D : V → V → Prop) [DecidableRel D] (nw : ∀ i, 0 ≤ w i)
    (t : ℝ) (i : V) :
    quadHingeTerm t (inLoad D w i) (w i) =
      t * qhCut D w t i - qhCut D w t i * inLoad D w i + w i * qhSlackB D w t i := by
  unfold qhCut quadHingeTerm qhSlackB
  have h := nw i
  split_ifs with l r
  · rw [max_eq_left (by linarith only [l] : t - inLoad D w i ≤ 0),min_eq_right h,
      max_eq_left (by linarith only [l,h] : t - inLoad D w i - w i ≤ 0)]
    ring
  · rw [max_eq_right (by linarith only [l] : 0 ≤ t - inLoad D w i),
      min_eq_right (by linarith only [r] : t - inLoad D w i ≤ w i),
      max_eq_left (by linarith only [r] : t - inLoad D w i - w i ≤ 0)]
    ring
  rw [max_eq_right (by linarith only [l] : 0 ≤ t - inLoad D w i),
    min_eq_left (by linarith only [r] : w i ≤ t - inLoad D w i),
    max_eq_right (by linarith only [r] : 0 ≤ t - inLoad D w i - w i)]
  ring

theorem conserve (nw : ∀ i, 0 ≤ w i) (mass : ∑ i, qhCut D w t i = t) :
    (∑ i, w i * price D w t i) = -quadHingeObj 3 D w t := by
  have z := sum_congr (s₁ := univ) rfl (fun i _ => site D nw t i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,mass,sum_mul_inLoad_eq_outLoad] at z
  rw [quadHingeObj,z,nonEdgeQuad_eq_sum_nonEdgeLoad,show fdnConst 3 = 3 by norm_num [fdnConst]]
  have row (i : V) : w i * price D w t i =
      3 * (w i * outLoad D (qhCut D w t) i) - w i * nonEdgeLoad D w i -
      3 * (w i * qhSlackB D w t i) := by unfold price; ring
  simp_rw [row,sum_sub_distrib,← mul_sum]
  ring

theorem Obstruction.negative (P : Obstruction D x y c) (hf : IsQFree D 2) :
    quadHingeObj 3 D (x + y) (∑ j, x j) = -c := by
  obtain ⟨cut,comp⟩ := P.recover hf
  let w := x + y
  let t := ∑ j, x j
  have nw (i : V) : 0 ≤ w i := add_nonneg (P.nx i) (P.ny i)
  have mass : ∑ i, qhCut D w t i = t := by rw [show qhCut D w t = x from cut]
  have row (i) : w i * price D w t i = w i * c := by
    rcases (P.nx i).eq_or_lt with hx|hx
    · rcases (P.ny i).eq_or_lt with hy|hy
      · simp [w,← hx,← hy]
      have a := price_upper D w t i
      rw [upper_tight D w t i (by rw [show qhComp D w t = y from comp]; exact hy),
        show qhCut D w t = x from cut,show qhComp D w t = y from comp,(P.right i hy).1,
        mul_zero,add_zero] at a
      rw [a]
    have a := price_lower hf nw mass i
    rw [lower_tight D w t i (by rw [show qhCut D w t = x from cut]; exact hx),
      show qhCut D w t = x from cut,show qhComp D w t = y from comp,(P.left i hx).1,
      mul_zero,add_zero] at a
    rw [a]
  have eq := conserve nw mass
  have sum : ∑ i, w i = 1 := P.mass
  simp_rw [row,← sum_mul,sum,one_mul] at eq
  change quadHingeObj 3 D w t = -c
  linarith only [eq]

theorem Obstruction.reject (P : Obstruction D x y c) (hf : IsQFree D 2) :
    ¬QuadHinge 3 D := by
  intro h
  have m := h (x + y) (∑ j, x j) (fun i => add_nonneg (P.nx i) (P.ny i))
    (sum_nonneg fun j _ => P.nx j) (sum_le_sum fun i _ => le_add_of_nonneg_right (P.ny i))
  have bad := P.negative hf
  unfold quadHingeObj at bad
  linarith only [m,bad,P.pos]

end
end LeanCH.DirectCapstone.HingePair
