import checkpoints.compromise_thirteen_20261202.th_Order38
import checkpoints.compromise_generic_20261201.cg_MaximumExclusion
import checkpoints.compromise_thirteen_20261202.moment.n39_d13_h14_rpooled_checks
import checkpoints.compromise_thirteen_20261202.moment.n39_d13_h15_rpooled_checks
import checkpoints.compromise_thirteen_20261202.cases.n39_d13_h16_rpooled_checks

namespace LeanCH.BR.CompromiseThirteenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven

theorem degree_thirteen_triangle {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 39)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 13) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  apply MaximumExclusion.triangle_of_pooled (by decide) (by decide) (by decide) (by decide) (by decide)
  intro h z low upper size
  rcases (show h = 14 ∨ h = 15 ∨ h = 16 by omega) with rfl | rfl | rfl
  · have : z = 11 := by omega
    subst z
    exact Or.inr ⟨Cases.n39_d13_h14_rpooled.weights,Cases.n39_d13_h14_rpooled.factors,Cases.n39_d13_h14_rpooled.checked⟩
  · have : z = 10 := by omega
    subst z
    exact Or.inr ⟨Cases.n39_d13_h15_rpooled.weights,Cases.n39_d13_h15_rpooled.factors,Cases.n39_d13_h15_rpooled.checked⟩
  · have : z = 9 := by omega
    subst z
    exact Or.inl ⟨Cases.n39_d13_h16_rpooled.weights,Cases.n39_d13_h16_rpooled.checked⟩

end LeanCH.BR.CompromiseThirteenOrder

/-- info: 'LeanCH.BR.CompromiseThirteenOrder.degree_thirteen_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseThirteenOrder.degree_thirteen_triangle
