import checkpoints.compromise_fifteen_20261202.ff_Triangle

namespace LeanCH.BR.CompromiseSixteenOrder
open CH.CompromiseGeneric.OrderExtension

theorem degree_sixteen_triangle_through_46 {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 46)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 16) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply of_top_order pos high _ D loops degree
  exact lift_top (n := 45) (d := 15) (by decide) (by decide)
    (fun E => CompromiseFifteenOrder.degree_fifteen_triangle E (by decide) (by decide))

end LeanCH.BR.CompromiseSixteenOrder

/-- info: 'LeanCH.BR.CompromiseSixteenOrder.degree_sixteen_triangle_through_46' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSixteenOrder.degree_sixteen_triangle_through_46
