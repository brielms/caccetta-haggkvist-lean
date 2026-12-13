import checkpoints.direct_capstone.DirectCH.PathReply

/-! # Pruning at real weights without forgetting the excluded arcs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {X Y U W : Finset (V × V)}
    {w : V → ℝ}

namespace Copies
open Filter Topology

private theorem counted (hf : IsQFree D 3)
    (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y)
    (n : V → ℕ) (pn : ∀ i, 0 < n i) :
    let v := fun i => (n i : ℝ)
    ∃ U W, Reply D X Y U W ∧
      2 * (pairMass v (arrows D) - pairMass v (gaps D)) + saving D v X + saving D v Y ≤
        deficit D v U + deficit D v W := by
  have flip {i j} (a : (i,j) ∈ gaps D) : (j,i) ∈ gaps D := by
    obtain ⟨e, f, g⟩ := mem_gaps.mp a
    exact mem_gaps.mpr ⟨e.symm, g, f⟩
  obtain ⟨Q, R, l, r, ap, le⟩ := prune_linked (lift_free hf n)
    (repeat_closed hf n (fun _ _ _ _ _ h => h))
    (repeat_mono n sx) (repeat_mono n sy)
    (fun _ _ h => repeat_iff.mpr (flip (sx (repeat_iff.mp h))))
    (fun _ _ h => repeat_iff.mpr (flip (sy (repeat_iff.mp h)))) (repeat_separate n sep)
  obtain ⟨U, su, left⟩ := choose_rows D Q
  obtain ⟨W, sw, right⟩ := choose_rows D R
  refine ⟨U, W, ⟨su.trans (avoid pn l), sw.trans (avoid pn r), apart ap su sw⟩, ?_⟩
  have cx := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (repeat_charge D n X))
  have cy := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (repeat_charge D n Y))
  have b := Nat.cast_le (α := ℝ) |>.mpr le
  push_cast at b
  rw [repeat_arrows, repeat_size, repeat_size, repeat_size, repeat_size] at b
  rw [repeat_size] at cx cy
  dsimp only [saving]
  linarith only [left, right, cx, cy, b]

private def copies (w : V → ℝ) (k : ℕ) (i : V) := ⌈((k : ℝ) + 1) * w i⌉₊ + 1

private def price (w : V → ℝ) (k : ℕ) (i : V) := (copies w k i : ℝ) / (k + 1)

omit [Fintype V] [DecidableEq V] in
private lemma limit (nn : ∀ i, 0 ≤ w i) (i : V) :
    Tendsto (fun k => price w k i) atTop (𝓝 (w i)) := by
  have z : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have upper : Tendsto (fun k : ℕ => w i + 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (w i)) := by
    simpa using (tendsto_const_nhds (x := w i)).add (z.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
  · intro k
    unfold price copies
    rw [le_div_iff₀ (by positivity), mul_comm (w i), Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  intro k
  have cp : 0 < (k : ℝ) + 1 := by positivity
  unfold price copies
  rw [div_le_iff₀ cp, add_mul (w i), mul_assoc, div_mul_cancel₀ _ cp.ne',
    mul_comm (w i), Nat.cast_add, Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (mul_nonneg cp.le (nn i))]

theorem reserved (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y) :
    ∃ U W, Reply D X Y U W ∧
      2 * (pairMass w (arrows D) - pairMass w (gaps D)) + saving D w X + saving D w Y ≤
        deficit D w U + deficit D w W := by
  classical
  have tw (T : Finset (V × V)) : Tendsto (fun k => pairMass (price w k) T) atTop
      (𝓝 (pairMass w T)) :=
    tendsto_finsetSum T fun x _ => (limit nn x.1).mul (limit nn x.2)
  have td (T : Finset (V × V)) : Tendsto (fun k => deficit D (price w k) T) atTop
      (𝓝 (deficit D w T)) := (tw T).sub (tw (second D T))
  have ts (T : Finset (V × V)) : Tendsto (fun k => saving D (price w k) T) atTop
      (𝓝 (saving D w T)) := (tw T).sub (tw (charge D T))
  by_contra! bad
  have late : ∀ U W, ∀ᶠ k in atTop, Reply D X Y U W →
      deficit D (price w k) U + deficit D (price w k) W <
        2 * (pairMass (price w k) (arrows D) - pairMass (price w k) (gaps D)) +
          saving D (price w k) X + saving D (price w k) Y := by
    intro U W
    by_cases h : Reply D X Y U W
    · have lt := ((td U).add (td W)).eventually_lt
        (((((tw (arrows D)).sub (tw (gaps D))).const_mul 2).add (ts X)).add (ts Y)) (bad U W h)
      exact lt.mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => (h hh).elim
  have allLate := eventually_all.mpr (fun U => eventually_all.mpr (late U))
  obtain ⟨k, too⟩ := allLate.exists
  obtain ⟨U, W, ok, le⟩ := counted hf sx sy sep (copies w k) (fun _ => Nat.succ_pos _)
  have no := too U W ok
  let c := (k : ℝ) + 1
  have cp : 0 < c := by unfold c; positivity
  have scale (S : Finset (V × V)) :
      pairMass (fun i => (copies w k i : ℝ)) S = c ^ 2 * pairMass (price w k) S := by
    rw [← scale_pair]
    simp only [price, c, mul_div_cancel₀ _ cp.ne']
  dsimp only [deficit, saving] at le no
  simp_rw [scale] at le
  linarith only [le, mul_lt_mul_of_pos_left no (sq_pos_of_pos cp)]

end Copies

end
end LeanCH.DirectCapstone.PathPrune
