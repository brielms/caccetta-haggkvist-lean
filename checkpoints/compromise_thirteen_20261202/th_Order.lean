import checkpoints.compromise_twelve_20261202.tw_Triangle
import checkpoints.compromise_generic_20261201.cg_OrderRestriction

namespace LeanCH.BR.CompromiseThirteenOrder
open CH.CompromiseGeneric.OrderExtension

theorem degree_thirteen_triangle_through_37 {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 37)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 13) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply of_top_order pos high _ D loops degree
  exact lift_top (n := 36) (d := 12) (by decide) (by decide)
    (fun E => CompromiseTwelveOrder.degree_twelve_triangle E (by decide) (by decide))

end LeanCH.BR.CompromiseThirteenOrder

/-- info: 'LeanCH.BR.CompromiseThirteenOrder.degree_thirteen_triangle_through_37' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseThirteenOrder.degree_thirteen_triangle_through_37
