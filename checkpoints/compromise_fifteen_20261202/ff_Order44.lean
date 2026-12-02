import checkpoints.compromise_fifteen_20261202.ff_Order
import checkpoints.compromise_fifteen_20261202.cases.n44_d15_h16_rpooled_checks
import checkpoints.compromise_fifteen_20261202.cases.n44_d15_h17_rpooled_checks

namespace LeanCH.BR.CompromiseFifteenOrder
open CH.CompromiseGeneric

theorem degree_fifteen_triangle_through_44 {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 44)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 15) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  apply MaximumExclusion.triangle_of_pooled (by decide) (by decide) (by decide) (by decide) (by decide)
  intro h z low upper size
  rcases (show h = 16 ∨ h = 17 by omega) with rfl | rfl
  · have : z = 12 := by omega
    subst z
    exact Or.inl ⟨Cases.n44_d15_h16_rpooled.weights,Cases.n44_d15_h16_rpooled.checked⟩
  · have : z = 11 := by omega
    subst z
    exact Or.inl ⟨Cases.n44_d15_h17_rpooled.weights,Cases.n44_d15_h17_rpooled.checked⟩

end LeanCH.BR.CompromiseFifteenOrder

/-- info: 'LeanCH.BR.CompromiseFifteenOrder.degree_fifteen_triangle_through_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseFifteenOrder.degree_fifteen_triangle_through_44
