import checkpoints.direct_capstone.DirectCH.PathCorners
import checkpoints.direct_capstone.DirectCH.PathInteger

/-! # Integer prices for two separate diagonal masks

At each copy of a tail, project the retained heads to a subset of the
old row. Its image reaches all copies of every available endpoint.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E F S U : Finset (V × V)}

variable {w b : V → ℝ}

def targets (D : V → V → Prop) [DecidableRel D] (E : Finset (V × V))
    (i : V) (T : Finset V) : Finset V :=
  (rowSet E i).filter fun k => ∃ j ∈ T, D j k

def RowBound (D : V → V → Prop) [DecidableRel D] (S E : Finset (V × V)) (w b : V → ℝ) :=
  ∀ i, ∀ T ⊆ rowSet S i, (∑ j ∈ T, w j) ≤ (∑ j ∈ targets D E i T, w j) + b i

lemma mem_targets {T : Finset V} :
    y ∈ targets D E i T ↔ (i, y) ∈ E ∧ ∃ j ∈ T, D j y := by
  simp only [targets, mem_filter, row_mem]

variable {n : V → ℕ} {Q : Finset (Copy n × Copy n)}

private lemma copy_row (sub : Q ⊆ repeatPairs n S)
    (bound : RowBound D S E (fun i => (n i : ℝ)) b) (a : Copy n) :
    ((rowSet Q a).card : ℝ) ≤
      ((rowSet (ends (liftD D n) (repeatPairs n E) Q) a).card : ℝ) + b a.1 := by
  let T := (rowSet Q a).image Sigma.fst
  have fit : T ⊆ rowSet S a.1 := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    exact row_mem.mpr (repeat_iff.mp (sub (row_mem.mp hv)))
  have first : rowSet Q a ⊆ fiberAll n T :=
    fun _ h => fiberAll_mem.mpr (mem_image_of_mem Sigma.fst h)
  have last : fiberAll n (targets D E a.1 T) ⊆ rowSet (ends (liftD D n) (repeatPairs n E) Q) a := by
    intro v hv
    obtain ⟨gap, i, hi, iv⟩ := mem_targets.mp (fiberAll_mem.mp hv)
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    exact row_mem.mpr (mem_ends.mpr ⟨repeat_iff.mpr gap, u, row_mem.mp hu, iv⟩)
  have small := bound _ T fit
  rw [← fiberAll_size, ← fiberAll_size] at small
  exact (Nat.cast_le.mpr (card_le_card first)).trans
    (small.trans (add_le_add_left (Nat.cast_le.mpr (card_le_card last)) _))

private lemma copy_total (sub : Q ⊆ repeatPairs n S)
    (bound : RowBound D S E (fun i => (n i : ℝ)) b) :
    (Q.card : ℝ) ≤ ((ends (liftD D n) (repeatPairs n E) Q).card : ℝ) +
      budget (fun i => (n i : ℝ)) b := by
  have h := sum_le_sum (s := univ) fun a _ => copy_row sub bound a
  rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, row_total, row_total,
    Fintype.sum_sigma (fun a : Copy n => b a.1)] at h
  simpa [budget] using h

theorem Corners.integer (h : Corners D S E F) (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    (n : V → ℕ) (bound : RowBound D S E (fun i => (n i : ℝ)) b) :
    let v := fun i => (n i : ℝ)
    2 * pairMass v S ≤ pairMass v E + pairMass v F + 2 * budget v b := by
  dsimp only
  have c : Corners (liftD D n) (repeatPairs n S) (repeatPairs n E) (repeatPairs n F) := by
    intro i j k l ij kl jk li
    obtain ⟨a, b⟩ := h i.1 j.1 k.1 l.1 (repeat_iff.mp ij) (repeat_iff.mp kl) jk li
    exact ⟨repeat_iff.mpr a, repeat_iff.mpr b⟩
  obtain ⟨U, W, su, sw, le⟩ := prune_corners c
    (fun _ _ t => repeat_iff.mpr (sym _ _ (repeat_iff.mp t)))
  have cu := copy_total su bound
  have cw := copy_total sw bound
  have r := Nat.cast_le (α := ℝ) |>.mpr le
  push_cast at r
  rw [repeat_size, repeat_size, repeat_size] at r
  linarith only [r, cu, cw]

theorem Corners.scaled (h : Corners D S E F) (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    {c : ℝ} (cp : 0 < c) (n : V → ℕ) (eq : ∀ i, (n i : ℝ) = c * w i)
    (bound : RowBound D S E w b) :
    2 * pairMass w S ≤ pairMass w E + pairMass w F + 2 * budget w b := by
  have test : RowBound D S E (fun i => (n i : ℝ)) (fun i => c * b i) := by
    intro i T st
    simp_rw [eq]
    rw [← mul_sum, ← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (bound i T st) cp.le
  have t := h.integer sym n test
  dsimp only at t
  have mass : budget (fun i => c * w i) (fun i => c * b i) = c ^ 2 * budget w b := by
    rw [budget, budget, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp_rw [eq, scale_pair, mass] at t
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos cp)
  linarith only [t]

end
end LeanCH.DirectCapstone.PathPrune
