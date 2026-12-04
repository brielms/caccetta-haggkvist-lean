import checkpoints.compromise_eleven_20261201.el_Triangle
import checkpoints.compromise_generic_20261201.cg_OrderExtension

namespace LeanCH.BR.CompromiseElevenOrder

/-- The order-33 theorem gives the triangle conclusion at every smaller
positive order by adding sources. -/
theorem degree_eleven_triangle_all_orders {n : ℕ} (D : CH.Digraph) (positive : 0<n) (size : n≤33)
    (lo : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 11) : CH.HasDirectedCycleAtMost D n 3 :=
  CH.CompromiseGeneric.OrderExtension.of_top_order positive size (fun E => degree_eleven_triangle E (by decide) (by decide)) D lo degree

end LeanCH.BR.CompromiseElevenOrder

/-- info: 'LeanCH.BR.CompromiseElevenOrder.degree_eleven_triangle_all_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseElevenOrder.degree_eleven_triangle_all_orders
