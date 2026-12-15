import checkpoints.direct_capstone.DirectCH.HingeExchange

/-! # Reversing a hinge failure without changing the graph order -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


omit [Fintype V] [DecidableEq V] in
private lemma split_at {a b d : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b)
    (lo : 0 < a → a ≤ d) (hi : 0 < b → d ≤ a) :
    min (a+b) (max 0 d) = a := by
  rcases na.eq_or_lt with h|h
  · rcases nb.eq_or_lt with k|k
    · rw [← h,← k,add_zero,min_eq_left (le_max_left ..)]
    rw [max_eq_left ((hi k).trans_eq h.symm),← h,zero_add,min_eq_right k.le]
  rcases nb.eq_or_lt with k|k
  · rw [← k,add_zero,min_eq_left ((lo h).trans (le_max_right ..))]
  rw [le_antisymm (hi k) (lo h),max_eq_right h.le,min_eq_right (le_add_of_nonneg_right k.le)]

private lemma gap_scale (D : V → V → Prop) [DecidableRel D] (a : ℝ) (z : V → ℝ) (i : V) :
    nonEdgeLoad (revAdj D) (fun j => a * z j) i = a * nonEdgeLoad D z i := by
  unfold nonEdgeLoad
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [revAdj,mul_ite,mul_zero]
  simp only [and_comm, and_assoc]

theorem exchange (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) (i : V) :
    lower (revAdj D) (fun j => (1/2) * y j) (fun j => 2 * x j) i = 2 * upper D x y i ∧
    upper (revAdj D) (fun j => (1/2) * y j) (fun j => 2 * x j) i = lower D x y i / 2 := by
  have ino : inLoad (revAdj D) (fun j => 2 * x j) i = 2 * outLoad D x i := by
    rw [inLoad,outLoad,mul_sum]; rfl
  have outi : outLoad (revAdj D) (fun j => (1/2) * y j) i = (1/2) * inLoad D y i := by
    rw [outLoad,inLoad,mul_sum]; rfl
  simp only [lower,upper,ino,outi,gap_scale]
  constructor <;> ring

namespace Obstruction
variable (P : Obstruction D x y c)
include P

theorem reverse_cut (hf : IsQFree D 2) :
    qhCut (revAdj D) ((fun j => (1/2) * y j) + (fun j => 2 * x j))
      ((∑ j, (1/2) * y j) + c/2) = fun j => (1/2) * y j := by
  funext i
  have eq := difference (isQFree_revAdj hf) (fun j => (1/2) * y j) (fun j => 2 * x j) i
  rw [(exchange D x y i).1,(exchange D x y i).2] at eq
  unfold qhCut
  rw [Pi.add_apply]
  apply split_at (mul_nonneg (by norm_num) (P.ny i)) (mul_nonneg (by norm_num) (P.nx i))
  · intro p
    obtain ⟨a,b⟩ := P.right i (pos_of_mul_pos_right p (by norm_num))
    linarith only [eq,a,b]
  intro p
  obtain ⟨a,b⟩ := P.left i (pos_of_mul_pos_right p (by norm_num))
  linarith only [eq,a,b]

theorem reverse_value (hf : IsQFree D 2) :
    quadHingeObj 3 (revAdj D) ((fun j => (1/2) * y j) + (fun j => 2 * x j))
      ((∑ j, (1/2) * y j) + c/2) = -c - 3 * c^2 / 4 := by
  rw [split_value (isQFree_revAdj hf) (fun i => mul_nonneg (by norm_num) (P.ny i))
    (fun i => mul_nonneg (by norm_num) (P.nx i)) (P.reverse_cut hf)]
  have row (i) : (1/2) * y i * lower (revAdj D) (fun j => (1/2) * y j) (fun j => 2 * x j) i +
      2 * x i * upper (revAdj D) (fun j => (1/2) * y j) (fun j => 2 * x j) i =
      (x i + y i) * c := by
    have a : x i * lower D x y i = x i * c := by
      rcases (P.nx i).eq_or_lt with h|h
      · simp [← h]
      rw [(P.left i h).1]
    have b : y i * upper D x y i = y i * c := by
      rcases (P.ny i).eq_or_lt with h|h
      · simp [← h]
      rw [(P.right i h).1]
    rw [(exchange D x y i).1,(exchange D x y i).2]
    linarith only [a,b]
  rw [sum_congr rfl (fun i _ => row i),← sum_mul,P.mass]
  ring

lemma cap : c ≤ 3 * ∑ j, x j := by
  have some : ∃ i, 0 < x i ∨ 0 < y i := by
    by_contra! h
    have z := sum_nonpos (s := univ) fun i _ => add_nonpos (h i).1 (h i).2
    rw [P.mass] at z
    exact one_pos.not_ge z
  obtain ⟨i,hi⟩ := some
  have a : c ≤ upper D x y i := hi.elim (fun h => (P.left i h).2)
    (fun h => (P.right i h).1.ge)
  have ge (z : V → ℝ) (nn : ∀ j, 0 ≤ z j) : 0 ≤ nonEdgeLoad D z i := by
    exact sum_nonneg fun j _ => by split <;> [exact nn j; exact le_rfl]
  have le : outLoad D x i ≤ ∑ j, x j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => P.nx j)
  unfold upper at a
  linarith only [a,ge x P.nx,ge y P.ny,le]

theorem reverse_bounds :
    0 < (∑ j, (1/2) * y j) + c/2 ∧ (∑ j, (1/2) * y j) + c/2 <
      ∑ j, ((1/2) * y j + 2 * x j) := by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  constructor
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => P.ny i)) (half_pos P.pos)
  linarith only [P.pos,P.cap]

theorem reverse_reject (hf : IsQFree D 2) : ¬QuadHinge 3 (revAdj D) := by
  intro ok
  have good := ok ((fun j => (1/2) * y j) + (fun j => 2 * x j)) _
    (fun j => add_nonneg (mul_nonneg (by norm_num) (P.ny j))
      (mul_nonneg (by norm_num) (P.nx j))) P.reverse_bounds.1.le P.reverse_bounds.2.le
  have neg := P.reverse_value hf
  unfold quadHingeObj at neg
  linarith only [good,neg,P.pos,sq_nonneg c]

end Obstruction

/-- Reversing the arcs preserves the full inequality on each oriented graph. -/
theorem reversal (hf : IsQFree D 2) : QuadHinge 3 (revAdj D) ↔ QuadHinge 3 D := by
  constructor
  · intro ok
    by_contra fail
    obtain ⟨_,_,_,P⟩ := exists_obstruction hf fail
    exact P.reverse_reject hf ok
  intro ok
  by_contra fail
  obtain ⟨_,_,_,P⟩ := exists_obstruction (isQFree_revAdj hf) fail
  exact P.reverse_reject (isQFree_revAdj hf) ok

end
end LeanCH.DirectCapstone.HingePair
