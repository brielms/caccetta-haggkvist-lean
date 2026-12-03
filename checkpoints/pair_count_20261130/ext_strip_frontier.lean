import checkpoints.pair_count_20261130.ext_pair_order
import checkpoints.laws_external_20261130.results.ext_pair_constant

namespace LeanCH.BR.ExtStripFrontier
open Finset ExtRowInduction ExtPairSharp

/-- All parameter restrictions on a putative counterexample in the strip.
Coordinates are cutoff q and minimum out-degree r, in that order. -/
theorem strip_frontier {q r : ℕ} (rq : r ≤ q) (bad : ¬ CHdegAt q r) :
    r ≤ 231 ∧ q ≤ r+31 ∧ q+6 ≤ 2*r ∧ ¬ PairRegion q r := by
  have outside : ¬ PairRegion q r := fun h => bad (ch_pair_region rq h)
  have hr : ¬ 232 ≤ r := fun h => bad (ExtPairOrder.ch_from_232 h rq)
  have hq : ¬ r+32 ≤ q := fun h => outside (ExtPairConstant.region_add_32 h)
  have two : 2 ≤ r := by
    by_contra! small
    rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    · apply bad
      intro D V ne _ _
      simpa using card_pos.mpr ne
    · exact bad base_one
  have window : ¬ 2*r-5 ≤ q := fun h => bad (ExtCapstoneDegree.capstone_degree two rq h)
  exact ⟨by omega,by omega,by omega,outside⟩

/-- Explicit candidate set in (cutoff, degree) coordinates. -/
def frontierCells : Set (ℕ × ℕ) :=
  {p | p.2 ≤ p.1 ∧ p.2 ≤ 231 ∧ p.1 ≤ p.2+31 ∧ p.1+6 ≤ 2*p.2 ∧ ¬PairRegion p.1 p.2}

theorem frontierCells_finite : frontierCells.Finite := by
  apply ((Set.finite_Iio (263 : ℕ)).prod (Set.finite_Iio (232 : ℕ))).subset
  intro p hp
  have hr : p.2 ≤ 231 := hp.2.1
  have hq : p.1 ≤ p.2+31 := hp.2.2.1
  exact ⟨show p.1 < 263 by omega, show p.2 < 232 by omega⟩

theorem open_strip_subset :
    {p : ℕ × ℕ | p.2 ≤ p.1 ∧ ¬ CHdegAt p.1 p.2} ⊆ frontierCells := by
  intro p h
  have data : p.2 ≤ p.1 ∧ ¬ CHdegAt p.1 p.2 := h
  exact ⟨data.1, strip_frontier data.1 data.2⟩

#print axioms strip_frontier
#print axioms frontierCells_finite
#print axioms open_strip_subset
end LeanCH.BR.ExtStripFrontier
