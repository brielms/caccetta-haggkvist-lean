import checkpoints.direct_capstone.DirectCH.DiagonalProduct

/-! # At the conjectured threshold the opposite residuals must have negative total product -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

open Duplex Adaptive

def imbalance (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) :=
  ledger D w (fun i k => (1 - quote D h i k) * (1 - quote D h k i)) +
    pairMass w (gaps D \ diagonals D)

theorem signed_gap (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (deg : ∀ i, (∑ j ∈ outN D i, w j) = r) (dense : (∑ i, w i) ≤ 3 * r)
    {h : V → V → ℝ} (H : Front D w h) :
    imbalance D w h + 2 * (∑ i, w i ^ 2) ≤ 0 := by
  have low : Floor D h (1 / 2) := by
    intro i j hj
    have a : j ∈ rowSet (arrows D) i := by rwa [arcs_row]
    obtain ⟨S, sub, js, p⟩ := (H i).witness _ a
    rw [arcs_row] at sub
    have u := p S (Subset.refl _)
    rw [sdiff_self, SquareRate.cost, reach_eq, SquareRate.cost, reach_eq] at u
    have zero : reached D i ∅ = ∅ := by ext; simp [reach_mem]
    rw [show (⊥ : Finset V) = ∅ from rfl, zero, sum_empty, sub_zero] at u
    have sp := sum_pos (s := S) (fun k _ => pw k) ⟨j,js⟩
    obtain ⟨l,hl,small⟩ := Cost.child_row hf (fun k => (pw k).le) beta_pos.le
      beta_lt beta_cubic S ⟨j,js⟩
    unfold beta at small
    apply le_of_mul_le_mul_right _ sp
    linarith only [u, deg i, deg l, leave_mass hf (fun k => (pw k).le) sub hl,
      small,pw l,sp]
  have s := signed_product hf pw pw H low
  change _ + 2 * pairMass w (arrows D) ≤ _ at s
  have a : pairMass w (arrows D) = (∑ i, w i) * r := by
    rw [arc_rows]
    simp_rw [deg, ← sum_mul]
  have eq : pairMass w (gaps D \ diagonals D) + pairMass w (diagonals D) =
      pairMass w (gaps D) := sum_sdiff (filter_subset _ _)
  have total : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => (pw i).le
  unfold imbalance
  linarith only [s,eq,a,Cost.pair_square hf w,mul_le_mul_of_nonneg_left dense total]

end
end LeanCH.DirectCapstone.DiagonalRepair
