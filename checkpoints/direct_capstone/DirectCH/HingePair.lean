import checkpoints.direct_capstone.DirectCH.QuadHinge

/-! # A symmetric two-weight system for the quadratic hinge at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


/-- The lower coordinate is priced by its incoming upper neighbors. -/
def lower (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) (i : V) :=
  3 * inLoad D y i - 4 * nonEdgeLoad D x i - nonEdgeLoad D y i

def upper (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) (i : V) :=
  3 * outLoad D x i - nonEdgeLoad D x i - nonEdgeLoad D y i

/-- Each occupied coordinate pays exactly the same positive number.
The other coordinate of an occupied vertex pays at least that number.
A vertex omitted on both sides has no constraint. -/
structure Obstruction (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) (c : ℝ) : Prop where
  nx : ∀ i, 0 ≤ x i
  ny : ∀ i, 0 ≤ y i
  mass : ∑ i, (x i + y i) = 1
  pos : 0 < c
  left : ∀ i, 0 < x i → lower D x y i = c ∧ c ≤ upper D x y i
  right : ∀ i, 0 < y i → upper D x y i = c ∧ c ≤ lower D x y i

lemma difference (hf : IsQFree D 2) (x y : V → ℝ) (i : V) :
    lower D x y i - upper D x y i =
      3 * (inLoad D (x + y) i + x i - ∑ j, x j) := by
  have add : inLoad D (x + y) i = inLoad D x i + inLoad D y i := by
    simp only [inLoad,Pi.add_apply,sum_add_distrib]
  rw [add,lower,upper]
  linarith only [oriented_vertex_partition hf x i]

lemma Obstruction.recover (P : Obstruction D x y c) (hf : IsQFree D 2) :
    qhCut D (x + y) (∑ j, x j) = x ∧ qhComp D (x + y) (∑ j, x j) = y := by
  have eq : qhCut D (x + y) (∑ j, x j) = x := by
    funext i
    have sum := difference hf x y i
    unfold qhCut
    rw [Pi.add_apply]
    rcases (P.nx i).eq_or_lt with z|pos
    · rcases (P.ny i).eq_or_lt with zy | py
      · rw [← z,← zy,add_zero,min_eq_left (le_max_left ..)]
      obtain ⟨l,h⟩ := P.right i py
      rw [max_eq_left (by linarith only [sum,z,l,h]),← z,zero_add,min_eq_right py.le]
    obtain ⟨l,h⟩ := P.left i pos
    rcases (P.ny i).eq_or_lt with zy | py
    · rw [← zy,add_zero,min_eq_left ((show x i ≤ (∑ j, x j) - inLoad D (x + y) i by
        linarith only [sum,l,h]).trans (le_max_right ..))]
    have a : (∑ j, x j) - inLoad D (x + y) i = x i := by
      linarith only [sum,l,(P.right i py).1]
    rw [a,max_eq_right pos.le,min_eq_right (le_add_of_nonneg_right py.le)]
  exact ⟨eq,by funext i; rw [qhComp,eq,Pi.add_apply,add_sub_cancel_left]⟩

lemma split_gap (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) (i : V) :
    nonEdgeLoad D w i =
      nonEdgeLoad D (qhCut D w t) i + nonEdgeLoad D (qhComp D w t) i := by
  unfold nonEdgeLoad
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split
  · exact (qhCut_add_qhComp D w t k).symm
  simp

def price (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) (i : V) :=
  3 * outLoad D (qhCut D w t) i - nonEdgeLoad D w i - 3 * qhSlackB D w t i

lemma price_upper (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) (i : V) :
    upper D (qhCut D w t) (qhComp D w t) i = price D w t i + 3 * qhSlackB D w t i := by
  rw [upper,price,split_gap D w t i]
  ring

lemma price_lower (hf : IsQFree D 2) (nw : ∀ i, 0 ≤ w i) (mass : ∑ i, qhCut D w t i = t)
    (i : V) :
    lower D (qhCut D w t) (qhComp D w t) i = price D w t i + 3 * qhSlackC D w t i := by
  have eq : qhCut D w t + qhComp D w t = w := funext (qhCut_add_qhComp D w t)
  have e := difference hf (qhCut D w t) (qhComp D w t) i
  rw [eq,mass,price_upper] at e
  linarith only [e,qh_complementarity_eq D nw t i]

omit [DecidableEq V] in
lemma upper_tight (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) (i : V)
    (p : 0 < qhComp D w t i) : qhSlackB D w t i = 0 := by
  have hi : qhCut D w t i < w i := sub_pos.mp p
  have b : t - inLoad D w i ≤ w i := by
    by_contra! h
    exact hi.not_ge (le_min le_rfl (h.le.trans (le_max_right ..)))
  exact max_eq_left (sub_nonpos.mpr b)

omit [DecidableEq V] in
lemma lower_tight (D : V → V → Prop) (w : V → ℝ) (t : ℝ) (i : V)
    [DecidableRel D] (p : 0 < qhCut D w t i) : qhSlackC D w t i = 0 := by
  have hi : 0 < max 0 (t - inLoad D w i) :=
    p.trans_le (min_le_right _ _)
  exact max_eq_left (sub_nonpos.mpr (sub_pos.mp ((lt_max_iff.mp hi).resolve_left (lt_irrefl _))).le)

end
end LeanCH.DirectCapstone.HingePair
