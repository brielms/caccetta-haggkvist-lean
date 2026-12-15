import checkpoints.direct_capstone.DirectCH.GapResponse
import checkpoints.direct_capstone.DirectCH.GapDrift

/-! # The single vertex test after cancelling the equalizer constant -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


/-- The gap charges are continuous. Arc charges are bounded by every
reachable gap charge. A successful response needs just one head. -/
def HeadTest (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ h, Law D w w h ∧ ∀ t, interval D h t → ∀ z, below D t z →
    ∃ j, (∑ k, w k) * ((∑ i ∈ inN D j, w i * z i j) - 2 * drift D w j) ≤ base D w t

theorem head_iff [Nonempty V] (hf : IsQFree D 3) (flat : ∀ i, slack D w i = d) :
    HeadTest D w ↔ Repairs D w := by
  have g : gain D w w = (∑ j, w j) * d := by
    change pairMass w (arrows D) - pairMass w (gaps D) = _
    rw [excess hf]
    change (∑ j, w j * slack D w j) = _
    simp_rw [flat,← sum_mul]
  have slope (j) : inLoad D w j - nonEdgeLoad D w j = 2 * drift D w j + d := by
    have eq : nonEdgeLoad D w j = ∑ k ∈ SeymourCuts.holes D j, w k := by
      simp [nonEdgeLoad,SeymourCuts.holes,sum_filter,ne_comm]
    rw [eq,← flat j]
    unfold drift slack inLoad outLoad
    linarith only [SeymourCuts.mass hf w j]
  rw [repairs_iff_responds]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  unfold Responds
  refine forall_congr' fun t => imp_congr_right fun _ => forall_congr' fun z =>
    imp_congr_right fun _ => exists_congr fun j => ?_
  rw [g,value,slope]
  constructor <;> intro e <;> linarith only [e]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

namespace LeanCH.DirectCapstone
open Finset UnitLoads SquareLift.Shortfall PathPrune

theorem literal_CH3_of_head_test
    (test : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 →
        HeadTest D (forward D) ∨ HeadTest (revAdj D) (forward (revAdj D))) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_mass_routing
  intro m hm D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (test m hm D first sat).imp
    (head_iff (d := 1) first.free (fun i => (forward_exact first i).2)).mp
    (head_iff (d := 1) first.reverse.free (fun i => (forward_exact first.reverse i).2)).mp

end LeanCH.DirectCapstone
