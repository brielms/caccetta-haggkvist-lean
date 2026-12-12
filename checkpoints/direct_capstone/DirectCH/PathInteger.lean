import checkpoints.direct_capstone.DirectCH.PathPrune
import checkpoints.direct_capstone.DirectCH.PathRows

/-! # Integer weights and a common scale for the two path bounds -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

/-- The masses of the selected missing pairs, minus the cost of
the last arcs on their returns. -/
def saving (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (X : Finset (V × V)) : ℝ :=
  pairMass w X - pairMass w (charge D X)

def budget (w b : V → ℝ) := ∑ i, w i * b i

theorem integer_bound (hf : IsQFree D 3)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (sx : X ⊆ E) (sy : Y ⊆ E)
    (sx' : ∀ i j, (i, j) ∈ X → (j, i) ∈ E)
    (sy' : ∀ i j, (i, j) ∈ Y → (j, i) ∈ E)
    (sep : separate X Y) (n : V → ℕ)
    (bound : Covers D (fun i => (n i : ℝ)) b) :
    let v := fun i => (n i : ℝ)
    2 * pairMass v (arrows D) + saving D v X + saving D v Y ≤
      2 * pairMass v E + 2 * budget v b := by
  dsimp only
  obtain ⟨U, W, su, sw, le⟩ := prune_directed (lift_free hf n) (repeat_closed hf n closed)
    (repeat_mono n sx) (repeat_mono n sy)
    (fun _ _ h => repeat_iff.mpr (sx' _ _ (repeat_iff.mp h)))
    (fun _ _ h => repeat_iff.mpr (sy' _ _ (repeat_iff.mp h))) (repeat_separate n sep)
  have cu := copy_price su bound
  have cw := copy_price sw bound
  have cx := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (repeat_charge D n X))
  have cy := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (repeat_charge D n Y))
  have r := Nat.cast_le (α := ℝ) |>.mpr le
  push_cast at r
  rw [repeat_arrows, repeat_size, repeat_size, repeat_size, repeat_size] at r
  rw [repeat_size] at cx cy
  unfold saving budget
  linarith only [cu, cw, r, cx, cy]

omit [Fintype V] [DecidableEq V] in
theorem scale_pair (w : V → ℝ) (X : Finset (V × V)) (c : ℝ) :
    pairMass (fun i => c * w i) X = c ^ 2 * pairMass w X := by
  rw [pairMass, pairMass, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem scaled_bound (hf : IsQFree D 3)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (sx : X ⊆ E) (sy : Y ⊆ E)
    (sx' : ∀ i j, (i, j) ∈ X → (j, i) ∈ E)
    (sy' : ∀ i j, (i, j) ∈ Y → (j, i) ∈ E)
    (sep : separate X Y) {c : ℝ} (cp : 0 < c) (n : V → ℕ)
    (eq : ∀ i, (n i : ℝ) = c * w i) (bound : Covers D w b) :
    2 * pairMass w (arrows D) + saving D w X + saving D w Y ≤
      2 * pairMass w E + 2 * budget w b := by
  have test : Covers D (fun i => (n i : ℝ)) (fun i => c * b i) := by
    intro i T st
    simp_rw [eq]
    rw [← mul_sum, ← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (bound i T st) cp.le
  have h := integer_bound hf closed sx sy sx' sy' sep n test
  dsimp only at h
  have mass : budget (fun i => c * w i) (fun i => c * b i) = c ^ 2 * budget w b := by
    rw [budget, budget, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  unfold saving at h ⊢
  simp_rw [eq, scale_pair, mass] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos cp)
  linarith only [h]

end
end LeanCH.DirectCapstone.PathPrune
