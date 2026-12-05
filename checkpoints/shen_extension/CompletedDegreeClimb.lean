import checkpoints.shen_extension.PrefixPromotion
import checkpoints.shen_extension.ReachDescentCatalog

namespace LeanCH.BR.CompletedDegreeClimb
open Finset BRq2 BRq3 BypassRepair CHRuleCatalog

/-- Evaluate the seeded reach bound using the full proved lower-degree bank. -/
theorem cycle_of_bound {n q r : ℕ} (D : CH.Digraph) (hn : 0 < n) (hq : 2 ≤ q)
    (hr : 9 < r) (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (room : n ≤ ShapeClimbMono.boundMF q r 9) : CH.HasDirectedCycleAtMost D n q := by
  by_contra no
  have free := qfree_of_noShort loopless no
  have deg : ∀ v ∈ range n, r ≤ (outN D (range n) v).card :=
    fun v hv => Compose.FloorSix.out_card degree (mem_range.mp hv)
  have limit := ShapeClimbMono.boundM_sound hq hr
    (fun q' t ht => PrefixPromotion.hosts_ten q' t (by omega)) free
    ⟨0, mem_range.mpr hn⟩ deg
  rw [card_range, ← ShapeClimbMono.boundMF_eq] at limit
  omega

#print axioms cycle_of_bound

/-- The minimal child's own degree supplies every lower quota at its cutoff.
This test has no degree or evaluation-span cutoff. -/
theorem minimal_order {p : Input} (bad : Bad p) (least : BypassDegreeDescent.MinimalChild p) :
    ShapeClimbFast.boundAt3F (cutoff p) p.s (p.s - 1) < p.n := by
  have hq := (remaining_from_run p bad).1
  have pos := bad.degree_pos
  have free := qfree_of_noShort bad.loopless bad.missing
  have deg : ∀ v ∈ range p.n, p.s ≤ (outN p.D (range p.n) v).card :=
    fun v hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  have limit := ShapeClimbFast.boundAt3F_sound (by omega : 2 ≤ cutoff p) pos
    (by omega : p.s - 1 < p.s)
    (fun t ht => ReachDescentCatalog.lower_quotas least (by omega) t (by omega))
    free ⟨0, mem_range.mpr bad.order⟩ deg
  simpa only [card_range] using limit

#print axioms minimal_order

/-- A bad input lies strictly beyond the climb supplied by degrees one to nine. -/
theorem order_of_bad {p : Input} (bad : Bad p) :
    ShapeClimbMono.boundMF (cutoff p) p.s 9 < p.n := by
  have cut := (remaining_from_run p bad).1
  exact lt_of_not_ge fun small => bad.missing
    (cycle_of_bound p.D bad.order (by omega) (PrefixPromotion.floor_ten bad)
      bad.loopless bad.degree small)

#print axioms order_of_bad

end LeanCH.BR.CompletedDegreeClimb
