import checkpoints.compromise_fourteen_20261202.ft_Triangle

namespace LeanCH.BR.CompromiseFifteenOrder
open CH.CompromiseGeneric.OrderExtension

theorem degree_fifteen_triangle_through_43 {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 43)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 15) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply of_top_order pos high _ D loops degree
  exact lift_top (n := 42) (d := 14) (by decide) (by decide)
    (fun E => CompromiseFourteenOrder.degree_fourteen_triangle E (by decide) (by decide))

end LeanCH.BR.CompromiseFifteenOrder

/-- info: 'LeanCH.BR.CompromiseFifteenOrder.degree_fifteen_triangle_through_43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseFifteenOrder.degree_fifteen_triangle_through_43
