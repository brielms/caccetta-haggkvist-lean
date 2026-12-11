import checkpoints.direct_capstone.DirectCH.ExactSupport
import checkpoints.direct_capstone.DirectCH.SeymourSupport

/-! # Weighted Seymour and the two inverse price vectors

A left-kernel probability for the Seymour score must put a positive
predecessor at every vertex if every edge belongs to a directed cycle.
This rules out equality in the comparison with the coordinatewise
maximum of the two inverse prices.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

namespace SeymourDeletion

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- The score against an arbitrary real price. -/
lemma score_load (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :
    ∑ j, score D i j * w j =
      w i + 2 * (∑ j ∈ outN D i, w j) + (∑ j ∈ inN D i, w j) - ∑ j, w j := by
  simp [score, add_mul, sub_mul, ite_mul, sum_add_distrib,
    sum_sub_distrib, outN, inN, sum_filter, mul_sum, mul_ite]

/-- An empty set of positive parents propagates backwards. The
kernel equation then gives a contradiction on a returning edge. -/
theorem kernel_parents (hf : IsQFree D 3)
    (sink : ∀ x, ∃ y, D x y) (ret : ∀ i j, D i j → ∃ k, hasWalk D k j i)
    (p : V → ℝ) (nn : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (ker : ∀ j, ∑ i, p i * score D i j = 0) (j : V) :
    ∃ i, D i j ∧ 0 < p i := by
  let empty := fun x => ∀ i, 0 < p i → ¬ D i x
  have points {x i : V} (miss : empty x) (pos : 0 < p i) (ne : i ≠ x) : D x i := by
    have nonpos (k : V) (_ : k ∈ univ) : p k * score D k x ≤ 0 := by
      rcases (nn k).eq_or_lt with eq | lt
      · simp [← eq]
      have no := miss k lt
      by_cases h : k = x
      · subst k
        simp [score, no]
      apply mul_nonpos_of_nonneg_of_nonpos lt.le
      simp only [score, h, no, ↓reduceIte]
      split <;> norm_num
    have z := (sum_eq_zero_iff_of_nonpos nonpos).mp (ker x) i (mem_univ i)
    by_contra no
    simp [score, ne, miss i pos, no, pos.ne'] at z
  have prev {x y : V} (miss : empty x) (e : D y x) : empty y := by
    intro i hi iy
    by_cases eq : i = x
    · subst i
      exact isQFree_asym (by decide) hf e iy
    exact isQFree_no_tri (by decide) hf e (points miss hi eq) iy
  have pull {x y : V} {k : ℕ} (path : hasWalk D k x y) (miss : empty y) : empty x := by
    induction k generalizing x with
    | zero => exact (show x = y from path).symm ▸ miss
    | succ k ih =>
      obtain ⟨z, e, w⟩ := path
      exact prev (ih w) e
  by_contra! bad
  have miss : empty j := fun i hi e => hi.not_ge (bad i e)
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, p i) ≠ 0 by rw [total]; norm_num)
  have hp := lt_of_le_of_ne' (nn i) hi
  have mi : empty i := by
    by_cases eq : i = j
    · exact eq.symm ▸ miss
    obtain ⟨_, path⟩ := ret _ _ (points miss hp eq)
    exact pull path miss
  obtain ⟨y, e⟩ := sink i
  obtain ⟨_, path⟩ := ret _ _ e
  exact pull path mi i hp e

/-- Either some row is strictly negative or the tied rows supply
an incoming arc at every vertex. -/
theorem strict_or_dominating [Nonempty V] (hf : IsQFree D 3)
    (sink : ∀ x, ∃ y, D x y) (ret : ∀ i j, D i j → ∃ k, hasWalk D k j i)
    (z : V → ℝ) (pos : ∀ i, 0 < z i) :
    (∃ i, ∑ j, score D i j * z j < 0) ∨
      ∀ y, ∃ i, D i y ∧ ∑ j, score D i j * z j = 0 := by
  by_cases h : ∃ i, ∑ j, score D i j * z j < 0
  · exact Or.inl h
  push Not at h
  obtain ⟨p, nn, total, supp, ker⟩ := left_kernel_of_nonneg_load hf z pos h
  right
  intro y
  obtain ⟨i, e, hi⟩ := kernel_parents hf sink ret p nn total ker y
  exact ⟨i, e, le_antisymm (le_of_not_gt fun lt => hi.ne' (supp i lt)) (h i)⟩

end SeymourDeletion

namespace UnitLoads.Tight
open SeymourDeletion
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {a b : V → ℝ} (T : Tight D 3 a b)
include T

omit [DecidableEq V] in
private lemma has_out (x : V) : ∃ y, D x y := by
  obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (T.right.branch x))
  exact ⟨y, mem_outN.mp hy⟩

/-- For prices above a, a strict comparison is possible even with
the coefficient on the new outgoing price arbitrarily close to two. -/
theorem raised_witness (z : V → ℝ) (base : ∀ i, a i ≤ z i)
    (raised : ∃ i, a i < z i) {c : ℝ} (hc : c < 2) :
    ∃ i, z i + 2 + (∑ j ∈ inN D i, z j) +
      c * (∑ j ∈ outN D i, (z j - a j)) < ∑ j, z j := by
  classical
  obtain ⟨v, hv⟩ := raised
  have pos (i) := (T.right.pos i).trans_le (base i)
  have enough (i : V) (lo : (∑ j, score D i j * z j) ≤ 0)
      (strict : (∑ j, score D i j * z j) < 0 ∨ D i v) :
      z i + 2 + (∑ j ∈ inN D i, z j) +
        c * (∑ j ∈ outN D i, (z j - a j)) < ∑ j, z j := by
    have gap : 0 ≤ ∑ j ∈ outN D i, (z j - a j) :=
      sum_nonneg fun j _ => sub_nonneg.mpr (base j)
    have good : c * (∑ j ∈ outN D i, (z j - a j)) + (∑ j, score D i j * z j) <
        2 * (∑ j ∈ outN D i, (z j - a j)) := by
      rcases strict with h | h
      · exact (add_lt_of_neg_right _ h).trans_le (mul_le_mul_of_nonneg_right hc.le gap)
      have g : 0 < ∑ j ∈ outN D i, (z j - a j) := sum_pos'
        (fun j _ => sub_nonneg.mpr (base j)) ⟨v, mem_outN.mpr h, sub_pos.mpr hv⟩
      exact (add_le_of_nonpos_right lo).trans_lt (mul_lt_mul_of_pos_right hc g)
    rw [score_load, sum_sub_distrib, T.row] at good
    rw [sum_sub_distrib, T.row]
    linarith only [good]
  rcases strict_or_dominating T.right.free T.has_out
      (fun i j e => ⟨_, T.covered i j e⟩) z pos with ⟨i, hi⟩ | all
  · exact ⟨i, enough i hi.le (.inl hi)⟩
  obtain ⟨i, iv, hi⟩ := all v
  exact ⟨i, enough i hi.le (.inr iv)⟩

/-- For every scale at which the transpose price overtakes the forward
price somewhere, a vertex witnesses a strict gap for their upper envelope. -/
theorem scaled_gap (t : ℝ) (cross : ∃ i, a i < t * b i) :
    ∃ i, 2 + t + max (a i) (t * b i) < ∑ j, max (a j) (t * b j) := by
  let z := fun j => max (a j) (t * b j)
  obtain ⟨v, hv⟩ := cross
  obtain ⟨i, h⟩ := T.raised_witness z (fun _ => le_max_left _ _)
    ⟨v, hv.trans_le (le_max_right _ _)⟩ (by norm_num : (0 : ℝ) < 2)
  have ineq : t ≤ ∑ j ∈ inN D i, z j := by
    have lower := sum_le_sum (s := inN D i) (fun j _ =>
      show t * b j ≤ z j from le_max_right _ _)
    rwa [← mul_sum, T.col, mul_one] at lower
  exact ⟨i, show 2 + t + z i < ∑ j, z j by linarith only [h, ineq]⟩

/-- A common price for both exact loads is impossible at cutoff three. -/
theorem different : ∃ i, a i < b i := by
  by_contra! le
  obtain ⟨i, hi⟩ := weighted_witness D T.right.free a T.right.pos
  rw [score_load, T.row] at hi
  have bound := sum_le_sum (s := inN D i) fun j _ => le j
  rw [T.col] at bound
  have total : ∑ i, a i ≤ 3 := by simpa using T.right.fits.1
  linarith only [bound, hi, total, T.right.pos i]

/-- Half the L1 distance between the two inverse prices strictly
exceeds the unused budget plus a positive coordinate of their maximum. -/
theorem imbalance :
    ∃ i, (3 - ∑ j, a j) + max (a i) (b i) < (∑ j, |a j - b j|) / 2 := by
  obtain ⟨i, h⟩ := T.scaled_gap 1 (by simpa only [one_mul] using T.different)
  simp only [one_mul] at h
  have eq (j) : |a j - b j| = 2 * max (a j) (b j) - a j - b j := by
    rcases le_total (a j) (b j) with e | e
    · rw [max_eq_right e, abs_of_nonpos (sub_nonpos.mpr e)]
      ring
    rw [max_eq_left e, abs_of_nonneg (sub_nonneg.mpr e)]
    ring
  refine ⟨i, ?_⟩
  simp only [eq, sum_sub_distrib, ← mul_sum]
  linarith only [T.mass, h]

end UnitLoads.Tight

end
end LeanCH.DirectCapstone
