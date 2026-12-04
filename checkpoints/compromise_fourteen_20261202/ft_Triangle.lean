import checkpoints.compromise_fourteen_20261202.ft_Order41
import checkpoints.compromise_generic_20261201.cg_MaximumExclusion
import checkpoints.compromise_fourteen_20261202.cases.n42_d14_h15_rpooled_checks
import checkpoints.compromise_fourteen_20261202.cases.n42_d14_h16_rpooled_checks
import checkpoints.compromise_fourteen_20261202.cases.n42_d14_h17_rpooled_checks

namespace LeanCH.BR.CompromiseFourteenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven

theorem degree_fourteen_triangle {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 42)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 14) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  apply MaximumExclusion.triangle_of_pooled (by decide) (by decide) (by decide) (by decide) (by decide)
  intro h z low upper size
  rcases (show h = 15 ∨ h = 16 ∨ h = 17 by omega) with rfl | rfl | rfl
  · have : z = 12 := by omega
    subst z
    exact Or.inr ⟨Cases.n42_d14_h15_rpooled.weights,Cases.n42_d14_h15_rpooled.factors,Cases.n42_d14_h15_rpooled.checked⟩
  · have : z = 11 := by omega
    subst z
    exact Or.inr ⟨Cases.n42_d14_h16_rpooled.weights,Cases.n42_d14_h16_rpooled.factors,Cases.n42_d14_h16_rpooled.checked⟩
  · have : z = 10 := by omega
    subst z
    exact Or.inl ⟨Cases.n42_d14_h17_rpooled.weights,Cases.n42_d14_h17_rpooled.checked⟩

end LeanCH.BR.CompromiseFourteenOrder

/-- info: 'LeanCH.BR.CompromiseFourteenOrder.degree_fourteen_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseFourteenOrder.degree_fourteen_triangle
