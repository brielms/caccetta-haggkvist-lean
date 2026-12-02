import checkpoints.compromise_eighteen_20261202.et_Order
import checkpoints.compromise_generic_20261201.cg_MixedPadding

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric MaximumExclusion

/-- The smaller maximum at order 53 is checked there. Adding a source takes
the other possibilities to the last two maximum-indegree tables at order 54. -/
theorem through_53_of_tables (small : Pooled 18 19 15) (middle : Pooled 18 21 14)
    (top : Pooled 18 22 13) {n : ℕ} (D : CH.Digraph) (pos : 0<n) (bound : n≤53)
    (lo : CH.Loopless D n) (deg : CH.MinOutdegreeAtLeast D n 18) : CH.HasDirectedCycleAtMost D n 3 := by
  apply orders_of_mixed_padding (d:=18) (m:=53) (N:=54) (b:=21)
    (by decide) (by decide) (by decide) (by decide) _ _ _ pos bound D lo deg
  · exact fun k hp hk => CompromiseSeventeenOrder.lower_eight k hp (hk.trans (by decide))
  · intro h z above upper part low
    obtain rfl : h=19 := by omega
    obtain rfl : z=15 := by omega
    exact small
  · intro h z upper part high
    rcases (show h=21 ∨ h=22 by omega) with rfl|rfl
    · obtain rfl : z=14 := by omega
      exact middle
    · obtain rfl : z=13 := by omega
      exact top

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.through_53_of_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.through_53_of_tables
