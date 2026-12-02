import checkpoints.compromise_eighteen_20261202.et_Padding
import checkpoints.compromise_eighteen_20261202.compact.n53h19.checks
import checkpoints.compromise_eighteen_20261202.compact.h21.checks
import checkpoints.compromise_eighteen_20261202.affine.h22.n54_d18_h22_rpooled_checks

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric

/-- Degree eighteen forces a short cycle at every positive order through 53. -/
theorem through_53 {n : ℕ} (D : CH.Digraph) (pos : 0<n) (bound : n≤53)
    (lo : CH.Loopless D n) (deg : CH.MinOutdegreeAtLeast D n 18) : CH.HasDirectedCycleAtMost D n 3 := by
  apply through_53_of_tables _ _ _ D pos bound lo deg
  · exact Or.inr ⟨Compact.n53_d18_h19_rpooled.weights,Compact.n53_d18_h19_rpooled.factors,
      Compact.n53_d18_h19_rpooled.checked⟩
  · exact Or.inr ⟨Compact.n54_d18_h21_rpooled.weights,Compact.n54_d18_h21_rpooled.factors,
      Compact.n54_d18_h21_rpooled.checked⟩
  · exact Or.inl ⟨Cases.n54_d18_h22_rpooled.weights,Cases.n54_d18_h22_rpooled.checked⟩

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.through_53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.through_53
