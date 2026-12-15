import checkpoints.direct_capstone.DirectCH.GapTarget
import checkpoints.direct_capstone.DirectCH.PathLiteral

/-! # Charging only the unmatched part of the smaller side -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


private lemma restricted (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (L : Limit D w w c x) (H : Finset V) :
    (∑ i ∈ H, w i * (2 * full D w i - slack D w i)) ≤
      (1+c) * unused D w w x := by
  let u i := if i ∈ H then w i / (1+c) else 0
  have pos := add_pos_of_pos_of_nonneg one_pos L.nn
  have nu (i) : 0 ≤ u i := by unfold u; split <;> [exact div_nonneg (pw i).le pos.le; exact le_rfl]
  have sym : flipSet (gaps D) = gaps D := by
    ext ⟨i,j⟩
    rw [flip_mem,mem_gaps,mem_gaps]
    exact ⟨fun h => ⟨h.1.symm,h.2.2,h.2.1⟩,fun h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  have left : TwoPrices D (arrows D) (gaps D) w w x := by
    intro i T st
    rw [arcs_row] at st
    rw [reach_eq]
    exact L.loss i T st
  have right : TwoPrices D (arrows D) (flipSet (gaps D)) w u 0 := by
    rw [sym]
    intro i T st
    rw [arcs_row] at st
    rw [reach_eq,Pi.zero_apply,add_zero]
    apply le_trans (sum_le_sum (s := T) (g := fun j => w j / (1+c)) (fun j _ => ?_))
    · rw [← sum_div,div_le_iff₀ pos,mul_comm]
      exact L.ratio i T st
    unfold u
    split
    · exact le_rfl
    exact div_nonneg (pw j).le pos.le
  have bound := CrossCut.bound (F := gaps D) (fun i => (pw i).le) (fun i => (pw i).le)
    nu left right (fun j i l k a b e g =>
      ⟨(arc_corners hf l k j i b a g e).1,(arc_corners hf j i l k a b e g).2⟩)
  have z : PathPrune.budget w 0 = 0 := by simp [PathPrune.budget]
  rw [z] at bound
  have gainle : Concessions.linear D w w u ≤ unused D w w x := by
    unfold Concessions.linear unused
    linarith only [bound]
  have scaled := mul_le_mul_of_nonneg_left gainle pos.le
  rw [Concessions.linear_sum,mul_sum] at scaled
  rw [← univ_inter H,← filter_mem_eq_inter,sum_filter]
  refine le_trans (le_of_eq ?_) scaled
  refine sum_congr rfl fun i _ => ?_
  have eq : nonEdgeLoad D w i = ∑ j ∈ SeymourCuts.holes D i, w j := by
    simp [nonEdgeLoad,SeymourCuts.holes,sum_filter,ne_comm]
  have row : 2 * full D w i - slack D w i = inLoad D w i - nonEdgeLoad D w i := by
    rw [eq]
    unfold full slack inLoad
    linarith only [SeymourCuts.mass hf w i]
  rw [row]
  unfold u
  split
  · field_simp
  ring

/-- The ordinary size mismatch is free. This strengthens the earlier
partial pressure by the entire term equal to the arc excess. -/
theorem extra (hf : IsQFree D 3) (pw : ∀ i, 0 < w i) (small : c ≤ 1)
    (L : Limit D w w c (fun i => max (full D w i) 0 + x i)) :
    pairMass w (arrows D) - pairMass w (gaps D) +
      c * (∑ i ∈ low D w, w i * slack D w i) ≤ 2 * c * PathPrune.budget w x := by
  let f (i) := max (full D w i) 0
  let H := univ \ low D w
  let B := PathPrune.budget w
  let P := pairMass w (arrows D) - pairMass w (gaps D)
  let D₀ := B f + B x
  let Y := ∑ i ∈ low D w, w i * slack D w i
  have a : (1+c) * P ≤ c * D₀ := by
    have m := total hf pw L
    simpa only [D₀,B,f,PathPrune.budget,P,mul_add,sum_add_distrib] using m
  have core : (∑ i ∈ H, w i * (2 * full D w i - slack D w i)) =
      2 * B f - P + Y := by
    have row : (∑ i ∈ H, w i * full D w i) = B f := by
      unfold H
      rw [← univ_inter (univ \ low D w),← filter_mem_eq_inter,sum_filter]
      unfold B PathPrune.budget f
      refine sum_congr rfl fun i _ => ?_
      by_cases h : full D w i ≤ 0
      · simp [low,h]
      simp [low,h,max_eq_left (le_of_not_ge h)]
    have ex : (∑ i ∈ H, w i * slack D w i) + Y = P :=
      (sum_sdiff (f := fun i => w i * slack D w i) (subset_univ (low D w))).trans (excess hf w).symm
    simp only [mul_sub,mul_left_comm (w _) (2 : ℝ),sum_sub_distrib,← mul_sum,row]
    linarith only [ex]
  have ub : 2 * B f - P + Y ≤ (1+c) * (D₀-P) := by
    have t := restricted hf pw L H
    rw [core] at t
    have e : unused D w w (fun i => max (full D w i) 0 + x i) = D₀-P := by
      unfold unused D₀ P B f PathPrune.budget
      simp only [mul_add,sum_add_distrib]
      rw [show crossMass w w (arrows D) = pairMass w (arrows D) by rfl]
      ring
    rwa [e] at t
  have t := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr small)
  have q := mul_le_mul_of_nonneg_left ub L.nn
  change P + c * Y ≤ 2 * c * B x
  unfold D₀ at q t
  linarith only [t,q]

theorem first_extra [Nonempty V] (F : UnitLoads.ShiftFirst D 3)
    (bound : Additional D (forward D) x) :
    2 * (∑ i, forward D i) + ∑ i ∈ low D (forward D), forward D i <
      2 * PathPrune.budget (forward D) x := by
  obtain ⟨c,hc,L⟩ := first_limit (x := fun i => max (full D (forward D) i) 0 + x i) F bound
  have p := extra F.free L.pos (by linarith only [hc]) L
  rw [excess F.free] at p
  simp only [slack,fun i => (forward_exact F i).2,mul_one] at p
  have pos := sum_pos (fun i _ => L.pos i) univ_nonempty
  by_contra! le
  linarith only [p,mul_le_mul_of_nonneg_left le L.nn,mul_lt_mul_of_pos_right hc pos]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
