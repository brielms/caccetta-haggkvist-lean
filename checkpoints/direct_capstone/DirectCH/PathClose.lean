import checkpoints.direct_capstone.DirectCH.PathReverse
import checkpoints.direct_capstone.DirectCH.ContactZeros

/-! # Comparing the two path costs at cutoff three

Every compatible pair of gap selections gives a lower bound on the
total row deficit. If one pair covers the deficit twice, the weighted
shifted bound follows. At a first shifted failure the exact gap between
those bounds is at least twice the total inverse mass.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

open UnitLoads SeymourCuts

def Paid (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ b X Y, Covers D w b ∧ X ⊆ gaps D ∧ Y ⊆ gaps D ∧ separate X Y ∧
    2 * budget w b ≤ saving D w X + saving D w Y

lemma arc_rows (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    pairMass w (arrows D) = ∑ i, w i * ∑ j ∈ outN D i, w j := by
  rw [pair_rows]
  simp [show ∀ i, rowSet (arrows D) i = outN D i by intro i; ext; simp [row_mem, mem_outN]]

lemma gap_rows (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    pairMass w (gaps D) = ∑ i, w i * ∑ j ∈ holes D i, w j := by
  rw [pair_rows]
  have row (i) : rowSet (gaps D) i = holes D i := by
    ext j
    simp [row_mem, holes, ne_comm]
  simp_rw [row]

theorem excess (hf : IsQFree D 3) (w : V → ℝ) :
    pairMass w (arrows D) - pairMass w (gaps D) =
      ∑ i, w i * (w i + 3 * (∑ j ∈ outN D i, w j) - ∑ j, w j) := by
  have flip : (∑ i, w i * ∑ j ∈ inN D i, w j) = ∑ i, w i * ∑ j ∈ outN D i, w j := by
    simp only [inN, outN, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  have each (i) :
      w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) =
        2 * (∑ j ∈ outN D i, w j) - (∑ j ∈ inN D i, w j) - ∑ j ∈ holes D i, w j := by
    linarith only [mass hf w i]
  rw [arc_rows, gap_rows]
  simp_rw [each, mul_sub, sum_sub_distrib, mul_left_comm (w _) (2 : ℝ), ← mul_sum, flip]
  ring

theorem Paid.small (P : Paid D w) (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) :
    pairMass w (arrows D) ≤ pairMass w (gaps D) := by
  obtain ⟨b, X, Y, bound, sx, sy, sep, cover⟩ := P
  linarith only [weighted_gaps hf sx sy sep nn bound, cover]

theorem Paid.row [Nonempty V] (P : Paid D w) (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  by_contra! bad
  have pos : ∃ i, 0 < w i := by
    by_contra! neg
    have z (i) := le_antisymm (neg i) (nn i)
    obtain ⟨i⟩ := ‹Nonempty V›
    simpa [z] using bad i
  have le := sub_nonpos.mpr (P.small hf nn)
  rw [excess hf] at le
  obtain ⟨i, hi⟩ := pos
  exact le.not_gt (sum_pos' (fun j _ => mul_nonneg (nn j) (sub_pos.mpr (bad j)).le)
    ⟨i, mem_univ _, mul_pos hi (sub_pos.mpr (bad i))⟩)

theorem equalizer_gap (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    {c : ℝ} (eq : ∀ i, w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = c)
    (bound : Covers D w b) (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y) :
    saving D w X + saving D w Y + 2 * c * (∑ j, w j) ≤ 2 * budget w b := by
  have t := excess hf w
  simp_rw [eq, ← sum_mul] at t
  linarith only [weighted_gaps hf sx sy sep nn bound, t]

def forward (D : V → V → Prop) [DecidableRel D] (i : V) :=
  ∑ j, shiftInverse D 3 i j

theorem forward_exact [Nonempty V] (F : ShiftFirst D 3) (i : V) :
    0 < forward D i ∧ forward D i + 3 * (∑ j ∈ outN D i, forward D j) -
      (∑ j, forward D j) = 1 := by
  have pos := F.reverse.column_pos i
  rw [shiftInverse_reverse] at pos
  exact ⟨pos, by simpa [forward] using F.row_sum i⟩

theorem no_payment [Nonempty V] (F : ShiftFirst D 3) (P : Paid D (forward D)) : False := by
  obtain ⟨i, low⟩ := P.row F.free fun j => (forward_exact F j).1.le
  linarith only [(forward_exact F i).2, low]

end
end LeanCH.DirectCapstone.PathPrune
