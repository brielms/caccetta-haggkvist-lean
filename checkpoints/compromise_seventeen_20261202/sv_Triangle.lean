import checkpoints.compromise_seventeen_20261202.sv_Cover
import checkpoints.compromise_seventeen_20261202.compact.paths1_4.checks
import checkpoints.compromise_seventeen_20261202.compact.paths5_6.checks
import checkpoints.compromise_seventeen_20261202.compact.paths7_8.checks
import checkpoints.compromise_seventeen_20261202.compact.paths9_10.checks
import checkpoints.compromise_seventeen_20261202.compact.paths11_11.checks
import checkpoints.compromise_seventeen_20261202.compact.paths12z0.checks
import checkpoints.compromise_seventeen_20261202.compact.paths12z1.checks
import checkpoints.compromise_seventeen_20261202.compact.end14.checks
import checkpoints.compromise_seventeen_20261202.compact.end15.checks
import checkpoints.compromise_seventeen_20261202.compact.one16_18.checks

namespace LeanCH.BR.CompromiseSeventeenOrder
open CH.CompromiseGeneric

theorem supplied_boxes : ∀ box∈coverBoxes, CertifiedBox box := by
  intro box member
  simp only [coverBoxes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_1_4.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_1_4.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_1_4.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_1_4.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_5_6.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_5_6.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_5_6.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_5_6.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_7_8.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_7_8.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_7_8.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_7_8.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_9_10.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_9_10.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_9_10.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_9_10.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_11_11.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_11_11.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_11_11.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_11_11.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_0_0.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_0_0.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_0_0.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_0_0.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_1_1.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_1_1.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_1_1.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_12_12_p1_2_2_1_1.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_14_14.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_14_14.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_14_14.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_14_14.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_15_15.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_15_15.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_15_15.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_0_2_13_13_p1_4_2_15_15.checked⟩
  · exact ⟨Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_4_2_16_18.weights,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_4_2_16_18.portWeights,
      Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_4_2_16_18.factors,Compact.n51_d17_h18_r1_p1_0_1_1_1_p1_4_2_16_18.checked⟩

/-- The full triangle row at degree seventeen, for every positive order through 51. -/
theorem degree_seventeen_triangle {n : ℕ} (D : CH.Digraph) (positive : 0<n) (order : n≤51)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 17) : CH.HasDirectedCycleAtMost D n 3 :=
  seventeen_of_boxes supplied_boxes n positive order D loops degree

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.degree_seventeen_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.degree_seventeen_triangle
