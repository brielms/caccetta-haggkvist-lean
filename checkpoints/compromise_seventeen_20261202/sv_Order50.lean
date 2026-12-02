import checkpoints.compromise_seventeen_20261202.sv_Prefix
import checkpoints.compromise_seventeen_20261202.sv_Order
import checkpoints.compromise_generic_20261201.cg_PaddedOrders
import checkpoints.compromise_seventeen_20261202.compact.h19.checks
import checkpoints.compromise_seventeen_20261202.cases.n51_d17_h20_rpooled_checks
import checkpoints.compromise_seventeen_20261202.cases.n51_d17_h21_rpooled_checks

namespace LeanCH.BR.CompromiseSeventeenOrder
open CH.CompromiseGeneric

theorem high_top {h z : ℕ} (upper : 3*h+5*17+4≤3*51) (part : 1+17+z+h=51) (hi : 19≤h) :
    MaximumExclusion.Pooled 17 h z := by
  rcases (show h=19 ∨ h=20 ∨ h=21 by omega) with rfl|rfl|rfl
  · obtain rfl : z=14 := by omega
    exact Or.inr ⟨Compact.n51_d17_h19_rpooled.weights,Compact.n51_d17_h19_rpooled.factors,
      Compact.n51_d17_h19_rpooled.checked⟩
  · obtain rfl : z=13 := by omega
    exact Or.inr ⟨Cases.n51_d17_h20_rpooled.weights,Cases.n51_d17_h20_rpooled.factors,
      Cases.n51_d17_h20_rpooled.checked⟩
  · obtain rfl : z=12 := by omega
    exact Or.inl ⟨Cases.n51_d17_h21_rpooled.weights,
      Cases.n51_d17_h21_rpooled.checked⟩

/-- A new source raises a maximum to at least 19 at order 51. -/
theorem degree_seventeen_triangle_through_50 {n : ℕ} (D : CH.Digraph) (pos : 0<n) (bound : n≤50)
    (lo : CH.Loopless D n) (deg : CH.MinOutdegreeAtLeast D n 17) : CH.HasDirectedCycleAtMost D n 3 := by
  apply MaximumExclusion.orders_of_padded_prefix (d:=17) (m:=50) (N:=51) (b:=19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _ pos bound D lo deg
  · exact fun k hp hk => lower_eight k hp (hk.trans (by decide))
  · exact fun _ _ upper part hi => high_top upper part hi

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.degree_seventeen_triangle_through_50' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.degree_seventeen_triangle_through_50