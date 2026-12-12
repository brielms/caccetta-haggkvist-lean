import checkpoints.direct_capstone.DirectCH.GapAllowance

/-! # The two path inequalities at a gap minimum

The forward estimate bounds total weight using excess outdegree.
On reversal, use the multiplier at the intermediate vertices. The
product of the multiplier and the original gap weights then cancels.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h z p : V → ℝ}

variable {a : ℝ}

lemma pair_square (hf : IsQFree D 3) (w : V → ℝ) :
    pairMass w (gaps D) + 2 * pairMass w (arrows D) + (∑ i, w i ^ 2) =
      (∑ i, w i) ^ 2 := by
  rw [gap_mass hf, distinctMass]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq]
  ring

private lemma rev_total (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) :
    crossMass w h (arrows (revAdj D)) = ∑ i, w i * ∑ j ∈ inN D i, h j := by
  rw [crossMass, ← univ_inter (arrows _), ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp only [inN, sum_filter, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : D j i <;> simp [revAdj, e]

theorem Dual.total_reversed (P : Dual D w h) :
    crossMass w h (arrows (revAdj D)) = pairMass w (gaps D) := by
  rw [rev_total]
  simp_rw [P.bill]
  exact self_chargeAt D w

theorem Dual.gap_identity (P : Dual D w h) (hf : IsQFree D 3) :
    pairMass h (gaps D) + 2 * (∑ i, w i * chargeAt D h i) + (∑ i, h i ^ 2) =
      pairMass w (gaps D) ^ 2 := by
  have eq := pair_square (isQFree_revAdj hf) h
  rw [rev_gaps, P.total] at eq
  have arc : pairMass h (arrows (revAdj D)) = ∑ i, h i * chargeAt D w i := by
    change crossMass h h _ = _
    rw [rev_total]
    simp_rw [P.bill]
  rwa [arc, flip_chargeAt] at eq

private lemma spent (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) (a : ℝ) :
    budget w (allowance D w h a) = a * pairMass w (gaps D) +
      (∑ i, w i * chargeAt D h i) + (∑ i, w i) - pairMass w (arrows D) - (∑ i, w i ^ 2) := by
  rw [← self_chargeAt, arc_rows, budget, mul_sum]
  simp only [allowance, exitsAt, mul_sub, mul_add, mul_one, sum_sub_distrib,
    sum_add_distrib, mul_left_comm (w _) a, sq]

theorem Dual.reverse_bound (P : Dual D w h) (hf : IsQFree D 3)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) (paid : ∀ i, 0 < chargeAt D w i) :
    2 * (pairMass w (arrows D) - ∑ i, w i) + 2 * (∑ i, w i ^ 2) + (∑ i, h i ^ 2) ≤
      (2 * a - 1) * pairMass w (gaps D) + pairMass w (gaps D) ^ 2 := by
  have m := mixed_gaps (b := allowance D w h a) (isQFree_revAdj hf)
    (fun i => (P.pos i).le) P.nn (fun j => P.reverse_cover hf ha lt sg j (paid j))
  rw [P.total_reversed, rev_gaps, spent] at m
  linarith only [P.gap_identity hf, m]

theorem forward_bound (hf : IsQFree D 3) (f : Feasible D 1 w) (pos : ∀ i, 0 < w i)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) :
    2 * (∑ i, w i) ≤ (1 + (1 - a) ^ 2) * pairMass w (gaps D) +
      2 * a * pairMass w (arrows D) := by
  let b (i : V) := exitsAt D w i - 1
  have local_bound (i : V) (T : Finset V) (st : T ⊆ outN D i) :
      (1 - a) * (∑ j ∈ T, w j) ≤ (∑ j ∈ reached D i T, w j) + b i := by
    rcases T.eq_empty_or_nonempty with rfl | ne
    · have hh : 0 ≤ b i := sub_nonneg.mpr (f.2.2 i (pos i))
      simpa [reached] using hh
    obtain ⟨j, hj, low⟩ := child_row hf f.1 ha.le lt sg T ne
    unfold b exitsAt
    linarith only [low, mul_pos ha (pos j), leave_mass hf f.1 st hj, f.2.2 j (pos j)]
  have m := ratio hf f.1 (sub_nonneg.mpr lt.le) local_bound
  have cost : budget w b = pairMass w (arrows D) - ∑ i, w i := by
    rw [budget, arc_rows]
    simp only [b, exitsAt, mul_sub, mul_one, sum_sub_distrib]
  rw [cost] at m
  linarith only [m]

end
end LeanCH.DirectCapstone.PathPrune.Cost
