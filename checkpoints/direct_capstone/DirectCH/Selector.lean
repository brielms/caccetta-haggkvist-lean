import checkpoints.direct_capstone.DirectCH.ArcCoupling
import checkpoints.direct_capstone.DirectCH.ShiftMinimal

/-! # Averaging the shifted rows

A selector B is row stochastic. The test is nonnegativity of −BH
against every finite Gram matrix with nonnegative entries, where
H = I + q A − J. Locality requires B to use only the current row
and the rows of its successors.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
  {B : V → V → ℝ} {q : ℕ}

def selectorCost (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (x : V → ℝ) (j : V) : ℝ :=
  x j + (q : ℝ) * (∑ k ∈ outN D j, x k) - ∑ k, x k

omit [Fintype V] in
def SelectorLocal (D : V → V → Prop) (B : V → V → ℝ) : Prop :=
  ∀ i j, B i j ≠ 0 → i = j ∨ D i j

structure SelectorBound (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (B : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ B i j
  total : ∀ i, ∑ j, B i j = 1
  test : ∀ (m : ℕ) (v : V → Fin m → ℝ), (∀ i k, 0 ≤ ∑ t, v i t * v k t) →
    (∑ i, ∑ j, B i j * selectorCost q D (fun k => ∑ t, v i t * v k t) j) ≤ 0

theorem selectorCost_smul (c : ℝ) (w : V → ℝ) (i : V) :
    selectorCost q D (fun k => c * w k) i = c * selectorCost q D w i := by
  simp only [selectorCost, ← mul_sum]
  ring

namespace SelectorBound

theorem scalar (h : SelectorBound q D B) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    (∑ i, w i * ∑ j, B i j * selectorCost q D w j) ≤ 0 := by
  have t := h.test 1 (fun i _ => w i)
    (fun i k => sum_nonneg fun _ _ => mul_nonneg (nn i) (nn k))
  simp only [Fin.sum_univ_one, selectorCost_smul] at t
  refine le_trans (le_of_eq ?_) t
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem smallRow [Nonempty V] (h : SelectorBound q D B) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    ∃ i, selectorCost q D w i ≤ 0 := by
  by_contra! bad
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! H
    have eq : w = 0 := funext fun i => le_antisymm (H i) (nn i)
    have t := bad (Classical.arbitrary V)
    simp [eq, selectorCost] at t
  have pos (a : V) : 0 < ∑ j, B a j * selectorCost q D w j := by
    obtain ⟨b, hb, n⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ j, B a j) ≠ 0 by rw [h.total]; exact one_ne_zero)
    exact sum_pos' (fun j _ => mul_nonneg (h.nn a j) (bad j).le)
      ⟨b, hb, mul_pos ((h.nn a b).lt_of_ne n.symm) (bad b)⟩
  exact (h.scalar w nn).not_gt (sum_pos' (fun j _ => mul_nonneg (nn j) (pos j).le)
    ⟨i, mem_univ _, mul_pos hi (pos i)⟩)

/-- A single distribution works for all nonnegative scalar prices. -/
theorem law [Nonempty V] (h : SelectorBound q D B) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → (∑ i, p i * selectorCost q D w i) ≤ 0 := by
  classical
  let M := fun i j : V => 1 - (if j = i then (1 : ℝ) else 0) -
    (if D i j then (q : ℝ) else 0)
  have eq (w : V → ℝ) (i : V) : (∑ j, M i j * w j) = -selectorCost q D w i := by
    simp only [M, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib, sum_ite_eq',
      mem_univ, ↓reduceIte, ← sum_filter, selectorCost, outN, ← mul_sum]
    ring
  have test (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : ∃ i, 0 ≤ ∑ j, M i j * w j := by
    obtain ⟨i, hi⟩ := h.smallRow w nn
    exact ⟨i, by rw [eq]; exact neg_nonneg.mpr hi⟩
  obtain ⟨p, nn, total, paid⟩ := (Endpoint.minimax M).mp test
  refine ⟨p, nn, total, fun w nw => ?_⟩
  have le : 0 ≤ ∑ j, (∑ i, p i * M i j) * w j :=
    sum_nonneg fun j _ => mul_nonneg (paid j) (nw j)
  simp only [sum_mul, mul_assoc] at le
  rw [sum_comm] at le
  simp only [← mul_sum, eq, mul_neg, sum_neg_distrib] at le
  exact neg_nonneg.mp le

end SelectorBound

/-- A graph with a selector cannot carry a strict shifted failure. -/
theorem UnitLoads.ShiftFirst.no_selector [Nonempty V] (h : UnitLoads.ShiftFirst D q)
    (b : SelectorBound q D B) : False := by
  obtain ⟨w, pos, fail⟩ := h.strict
  obtain ⟨i, le⟩ := b.smallRow w fun i => (pos i).le
  exact (sub_pos.mpr (fail i)).not_ge le

theorem literal_CH_of_selector
    (test : ∀ (q m : ℕ) [NeZero m] (D : Fin m → Fin m → Prop) [DecidableRel D],
      UnitLoads.ShiftFirst D q → ShortReturnComplete D q →
        ∃ B, SelectorBound q D B) :
    CH.CaccettaHaggkvistConjecture := by
  by_contra h
  obtain ⟨q, m, hm, D, _, first, complete⟩ := UnitLoads.shiftFirst_of_not_CH h
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨B, bound⟩ := test q m D first complete
  exact first.no_selector bound

end
end LeanCH.DirectCapstone
