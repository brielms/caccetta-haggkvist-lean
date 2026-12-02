import checkpoints.compromise_thirteen_20261202.th_Triangle

namespace LeanCH.BR.CompromiseFourteenOrder
open CH.CompromiseGeneric.OrderExtension

theorem degree_fourteen_triangle_through_40 {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 40)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 14) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply of_top_order pos high _ D loops degree
  exact lift_top (n := 39) (d := 13) (by decide) (by decide)
    (fun E => CompromiseThirteenOrder.degree_thirteen_triangle E (by decide) (by decide))

end LeanCH.BR.CompromiseFourteenOrder

/-- info: 'LeanCH.BR.CompromiseFourteenOrder.degree_fourteen_triangle_through_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseFourteenOrder.degree_fourteen_triangle_through_40
