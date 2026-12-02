import checkpoints.compromise_seventeen_20261202.sv_Triangle

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric.OrderExtension

theorem degree_eighteen_triangle_through_52 {n : ℕ} (D : CH.Digraph) (pos : 0<n) (order : n≤52)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 18) : CH.HasDirectedCycleAtMost D n 3 := by
  apply of_top_order pos order _ D loops degree
  exact lift_top (n:=51) (d:=17) (by decide) (by decide)
    (fun E => CompromiseSeventeenOrder.degree_seventeen_triangle E (by decide) (by decide))

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.degree_eighteen_triangle_through_52' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.degree_eighteen_triangle_through_52