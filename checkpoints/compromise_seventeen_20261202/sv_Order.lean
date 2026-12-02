import checkpoints.compromise_sixteen_20261202.sx_Triangle

namespace LeanCH.BR.CompromiseSeventeenOrder
open CH.CompromiseGeneric.OrderExtension

theorem degree_seventeen_triangle_through_49 {n : ℕ} (D : CH.Digraph) (pos : 0<n) (order : n≤49)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 17) : CH.HasDirectedCycleAtMost D n 3 := by
  apply of_top_order pos order _ D loops degree
  exact lift_top (n:=48) (d:=16) (by decide) (by decide)
    (fun E => CompromiseSixteenOrder.degree_sixteen_triangle E (by decide) (by decide))

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.degree_seventeen_triangle_through_49' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.degree_seventeen_triangle_through_49